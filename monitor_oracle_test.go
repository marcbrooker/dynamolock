/*
Copyright 2026 U. Cirello (cirello.io and github.com/cirello-io)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
*/

package dynamolock

// The client side of the Veil oracle (verification/monitor/Oracle.lean,
// scripts/build-veil-oracle.sh): a process that executes the protocol
// model's own transitions on a model state, one line in and one line out.

import (
	"bufio"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
)

// monClients is the number of clients the oracle is built for
// (DynamoLockMonitor.N).
const monClients = 3

// oraclePath is the oracle binary: DYNAMOLOCK_VEIL_ORACLE, or where
// scripts/build-veil-oracle.sh puts it.
func oraclePath() string {
	if p := os.Getenv("DYNAMOLOCK_VEIL_ORACLE"); p != "" {
		return p
	}
	p, _ := filepath.Abs("target/veil-oracle/ModelCheckerMain")
	return p
}

// modelClient is one client's fields in a model state, as the oracle prints
// them (`perClient` in Oracle.lean). Booleans are bools, enums are strings.
type modelClient struct {
	phase                      string
	holds                      bool
	stamp, myFence, myVer      uint64
	obsValid                   bool
	obsVer                     uint64
	obsRel                     bool
	obsTime                    uint64
	pendValid                  bool
	pendNonce, pendSend        uint64
	rq, rqKind                 string
	rqExpect, rqFence, rqSend  uint64
	rqNonce                    uint64
	rsOk, rsMine               bool
	rsFence, rsVer             uint64
	rsRel                      bool
	rsWriter                   uint64
	zb                         bool
	zbKind                     string
	zbExpect, zbFence, zbNonce uint64
	rd                         string
	rdSend                     uint64
	rdMine                     bool
	rdFence, rdVer             uint64
	rdRel                      bool
	rdWriter                   uint64
}

// model is a whole model state.
type model struct {
	now          uint64
	sOwner       int
	sFence, sVer uint64
	sRel         bool
	sWriter      uint64
	nonceCtr     uint64
	resFence     uint64
	resBad       bool
	fenceDecr    bool
	lostWrongly  bool
	clients      [monClients]modelClient
}

const (
	modelGlobals   = 11
	modelPerClient = 36
)

type fieldReader struct {
	f   []string
	err error
}

func (r *fieldReader) next() string {
	if len(r.f) == 0 {
		r.err = fmt.Errorf("too few fields")
		return ""
	}
	s := r.f[0]
	r.f = r.f[1:]
	return s
}

func (r *fieldReader) num() uint64 {
	s := r.next()
	n, err := strconv.ParseUint(s, 10, 64)
	if err != nil && r.err == nil {
		r.err = fmt.Errorf("bad number %q", s)
	}
	return n
}

func (r *fieldReader) boolean() bool {
	switch s := r.next(); s {
	case "0":
		return false
	case "1":
		return true
	default:
		if r.err == nil {
			r.err = fmt.Errorf("bad bool %q", s)
		}
		return false
	}
}

func parseModel(fields []string) (model, error) {
	var m model
	if len(fields) != modelGlobals+monClients*modelPerClient {
		return m, fmt.Errorf("expected %d fields, got %d", modelGlobals+monClients*modelPerClient, len(fields))
	}
	r := &fieldReader{f: fields}
	m.now = r.num()
	m.sOwner = int(r.num())
	m.sFence = r.num()
	m.sVer = r.num()
	m.sRel = r.boolean()
	m.sWriter = r.num()
	m.nonceCtr = r.num()
	m.resFence = r.num()
	m.resBad = r.boolean()
	m.fenceDecr = r.boolean()
	m.lostWrongly = r.boolean()
	for i := range m.clients {
		v := &m.clients[i]
		v.phase = r.next()
		v.holds = r.boolean()
		v.stamp, v.myFence, v.myVer = r.num(), r.num(), r.num()
		v.obsValid = r.boolean()
		v.obsVer = r.num()
		v.obsRel = r.boolean()
		v.obsTime = r.num()
		v.pendValid = r.boolean()
		v.pendNonce, v.pendSend = r.num(), r.num()
		v.rq, v.rqKind = r.next(), r.next()
		v.rqExpect, v.rqFence, v.rqSend, v.rqNonce = r.num(), r.num(), r.num(), r.num()
		v.rsOk, v.rsMine = r.boolean(), r.boolean()
		v.rsFence, v.rsVer = r.num(), r.num()
		v.rsRel = r.boolean()
		v.rsWriter = r.num()
		v.zb = r.boolean()
		v.zbKind = r.next()
		v.zbExpect, v.zbFence, v.zbNonce = r.num(), r.num(), r.num()
		v.rd = r.next()
		v.rdSend = r.num()
		v.rdMine = r.boolean()
		v.rdFence, v.rdVer = r.num(), r.num()
		v.rdRel = r.boolean()
		v.rdWriter = r.num()
	}
	return m, r.err
}

// oracle is a running oracle process.
type oracle struct {
	cmd *exec.Cmd
	in  io.WriteCloser
	out *bufio.Reader
}

func startOracle(path string) (*oracle, error) {
	cmd := exec.Command(path)
	cmd.Stderr = os.Stderr
	in, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	return &oracle{cmd: cmd, in: in, out: bufio.NewReaderSize(out, 1<<16)}, nil
}

func (o *oracle) close() {
	_, _ = io.WriteString(o.in, "quit\n")
	_ = o.in.Close()
	_ = o.cmd.Wait()
}

// reply is the oracle's answer: a state, or the index of the first label
// that did not execute and why (disabled, assert, nondet).
type reply struct {
	m      model
	failed bool
	index  int
	why    string
}

func (o *oracle) ask(line string) (reply, error) {
	if _, err := io.WriteString(o.in, line+"\n"); err != nil {
		return reply{}, err
	}
	out, err := o.out.ReadString('\n')
	if err != nil {
		return reply{}, fmt.Errorf("oracle: %w (after %q)", err, line)
	}
	f := strings.Fields(out)
	switch {
	case len(f) > 0 && f[0] == "S":
		m, err := parseModel(f[1:])
		if err != nil {
			return reply{}, fmt.Errorf("oracle printed a state this monitor cannot read (%w): %s", err, out)
		}
		return reply{m: m}, nil
	case len(f) >= 3 && f[0] == "F":
		i, _ := strconv.Atoi(f[1])
		return reply{failed: true, index: i, why: f[2]}, nil
	}
	return reply{}, fmt.Errorf("oracle did not understand %q: %s", line, out)
}

// init starts the model with holdMax and waitMin (milliseconds). Clients do
// not share an owner id.
func (o *oracle) init(hold, lease uint64) (model, error) {
	r, err := o.ask(fmt.Sprintf("init %d %d 0", hold, lease))
	if err != nil {
		return model{}, err
	}
	if r.failed {
		return model{}, fmt.Errorf("the model has no initial state with sOwner = 0")
	}
	return r.m, nil
}

func (o *oracle) tick(k uint64) (reply, error) { return o.ask(fmt.Sprintf("tick %d", k)) }

func (o *oracle) run(labels []string) (reply, error) {
	return o.ask("run " + strings.Join(labels, ";"))
}
func (o *oracle) peek(labels []string) (reply, error) {
	return o.ask("peek " + strings.Join(labels, ";"))
}
