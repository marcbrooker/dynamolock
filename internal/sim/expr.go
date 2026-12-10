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

package sim

import (
	"bytes"
	"fmt"
	"strings"
	"unicode"

	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

// The subset of DynamoDB's expression language the fork and upstream
// dynamolock use:
//
//	condition := term ("OR" term)*
//	term      := factor ("AND" factor)*
//	factor    := "(" condition ")"
//	           | ("attribute_exists" | "attribute_not_exists") "(" name ")"
//	           | operand "=" operand
//	operand   := name | value        (name: #placeholder, value: :placeholder)
//	update    := clause (newline? clause)*
//	clause    := "SET" name "=" value ("," name "=" value)*
//	           | "REMOVE" name ("," name)*

type exprCtx struct {
	names  map[string]string
	values map[string]types.AttributeValue
	item   map[string]types.AttributeValue // nil: absent
}

type parser struct {
	toks []string
	pos  int
	ctx  exprCtx
}

func tokenize(s string) []string {
	var toks []string
	i := 0
	for i < len(s) {
		r := rune(s[i])
		switch {
		case unicode.IsSpace(r):
			i++
		case strings.ContainsRune("(),=", r):
			toks = append(toks, string(r))
			i++
		default:
			j := i
			for j < len(s) && !unicode.IsSpace(rune(s[j])) && !strings.ContainsRune("(),=", rune(s[j])) {
				j++
			}
			toks = append(toks, s[i:j])
			i = j
		}
	}
	return toks
}

func (p *parser) peek() string {
	if p.pos < len(p.toks) {
		return p.toks[p.pos]
	}
	return ""
}

func (p *parser) next() string {
	t := p.peek()
	p.pos++
	return t
}

func (p *parser) expect(t string) error {
	if got := p.next(); got != t {
		return fmt.Errorf("sim: expression: want %q, got %q", t, got)
	}
	return nil
}

func (p *parser) name(tok string) (string, error) {
	if n, ok := p.ctx.names[tok]; ok {
		return n, nil
	}
	return "", fmt.Errorf("sim: expression: unknown name %q", tok)
}

func (p *parser) operand(tok string) (types.AttributeValue, bool, error) {
	if strings.HasPrefix(tok, ":") {
		v, ok := p.ctx.values[tok]
		if !ok {
			return nil, false, fmt.Errorf("sim: expression: unknown value %q", tok)
		}
		return v, true, nil
	}
	n, err := p.name(tok)
	if err != nil {
		return nil, false, err
	}
	v, ok := p.ctx.item[n]
	return v, ok, nil
}

func (p *parser) condition() (bool, error) {
	v, err := p.term()
	if err != nil {
		return false, err
	}
	for p.peek() == "OR" {
		p.next()
		w, err := p.term()
		if err != nil {
			return false, err
		}
		v = v || w
	}
	return v, nil
}

func (p *parser) term() (bool, error) {
	v, err := p.factor()
	if err != nil {
		return false, err
	}
	for p.peek() == "AND" {
		p.next()
		w, err := p.factor()
		if err != nil {
			return false, err
		}
		v = v && w
	}
	return v, nil
}

func (p *parser) factor() (bool, error) {
	switch t := p.next(); t {
	case "(":
		v, err := p.condition()
		if err != nil {
			return false, err
		}
		return v, p.expect(")")
	case "attribute_exists", "attribute_not_exists":
		if err := p.expect("("); err != nil {
			return false, err
		}
		n, err := p.name(p.next())
		if err != nil {
			return false, err
		}
		if err := p.expect(")"); err != nil {
			return false, err
		}
		_, present := p.ctx.item[n]
		return present == (t == "attribute_exists"), nil
	default:
		a, aok, err := p.operand(t)
		if err != nil {
			return false, err
		}
		if err := p.expect("="); err != nil {
			return false, err
		}
		b, bok, err := p.operand(p.next())
		if err != nil {
			return false, err
		}
		return aok && bok && equalAV(a, b), nil
	}
}

func equalAV(a, b types.AttributeValue) bool {
	switch x := a.(type) {
	case *types.AttributeValueMemberS:
		y, ok := b.(*types.AttributeValueMemberS)
		return ok && x.Value == y.Value
	case *types.AttributeValueMemberN:
		y, ok := b.(*types.AttributeValueMemberN)
		return ok && x.Value == y.Value
	case *types.AttributeValueMemberBOOL:
		y, ok := b.(*types.AttributeValueMemberBOOL)
		return ok && x.Value == y.Value
	case *types.AttributeValueMemberB:
		y, ok := b.(*types.AttributeValueMemberB)
		return ok && bytes.Equal(x.Value, y.Value)
	}
	return false
}

// evalCondition reports whether cond holds for item (nil: absent). An
// empty condition holds.
func evalCondition(cond string, ctx exprCtx) (bool, error) {
	if strings.TrimSpace(cond) == "" {
		return true, nil
	}
	p := &parser{toks: tokenize(cond), ctx: ctx}
	v, err := p.condition()
	if err != nil {
		return false, err
	}
	if p.pos != len(p.toks) {
		return false, fmt.Errorf("sim: expression: trailing %q in %q", p.peek(), cond)
	}
	return v, nil
}

// applyUpdate applies a SET/REMOVE update expression to item in place.
func applyUpdate(update string, ctx exprCtx, item map[string]types.AttributeValue) error {
	p := &parser{toks: tokenize(update), ctx: ctx}
	for p.pos < len(p.toks) {
		switch kw := p.next(); kw {
		case "SET":
			for {
				n, err := p.name(p.next())
				if err != nil {
					return err
				}
				if err := p.expect("="); err != nil {
					return err
				}
				v, ok := ctx.values[p.next()]
				if !ok {
					return fmt.Errorf("sim: update: SET %s needs a value", n)
				}
				item[n] = v
				if p.peek() != "," {
					break
				}
				p.next()
			}
		case "REMOVE":
			for {
				n, err := p.name(p.next())
				if err != nil {
					return err
				}
				delete(item, n)
				if p.peek() != "," {
					break
				}
				p.next()
			}
		default:
			return fmt.Errorf("sim: update: unexpected %q in %q", kw, update)
		}
	}
	return nil
}
