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

// Fuzzing of the lock item decoder (docs/spec.md P10).
//
//	go test -run XXX -fuzz=FuzzDecode -fuzztime=120s .

import (
	"bytes"
	"errors"
	"maps"
	"testing"

	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

// fuzzValue builds an attribute value of one of the types a hostile or
// corrupted item could hold, from a selector and a string.
func fuzzValue(kind uint8, s string) types.AttributeValue {
	switch kind % 6 {
	case 0:
		return nil // absent
	case 1:
		return &types.AttributeValueMemberN{Value: s}
	case 2:
		return &types.AttributeValueMemberS{Value: s}
	case 3:
		return &types.AttributeValueMemberB{Value: []byte(s)}
	case 4:
		return &types.AttributeValueMemberBOOL{Value: len(s)%2 == 0}
	default:
		return &types.AttributeValueMemberNULL{Value: true}
	}
}

func FuzzDecode(f *testing.F) {
	// Valid items, then each protocol attribute broken in turn.
	f.Add(uint8(1), "7", uint8(1), "3", uint8(1), "3", uint8(1), "0", uint8(1), "3000", uint8(4), "", uint8(2), "me", uint8(3), "data", "extra", "x", false)
	f.Add(uint8(1), "9223372036854775807", uint8(1), "9223372036854775807", uint8(1), "9223372036854775807", uint8(1), "9223372036854775807", uint8(1), "9223372036854775807", uint8(4), "ab", uint8(0), "", uint8(0), "", "", "", true)
	f.Add(uint8(1), "0", uint8(1), "1", uint8(1), "1", uint8(1), "0", uint8(1), "1", uint8(4), "", uint8(0), "", uint8(0), "", "", "", false)
	f.Add(uint8(1), "7", uint8(1), "5", uint8(1), "3", uint8(1), "0", uint8(1), "1", uint8(4), "", uint8(0), "", uint8(0), "", "", "", false)
	f.Add(uint8(1), "9223372036854775808", uint8(1), "1", uint8(1), "1", uint8(1), "0", uint8(1), "1", uint8(4), "", uint8(0), "", uint8(0), "", "", "", false)
	f.Add(uint8(1), "-1", uint8(1), "+1", uint8(1), "1e3", uint8(1), "0x10", uint8(1), "1.5", uint8(4), "", uint8(0), "", uint8(0), "", "", "", false)
	f.Add(uint8(2), "7", uint8(1), "1", uint8(1), "1", uint8(1), "0", uint8(1), "1", uint8(4), "", uint8(0), "", uint8(0), "", "", "", false)
	f.Add(uint8(1), "7", uint8(1), "1", uint8(1), "1", uint8(1), "0", uint8(1), "1", uint8(2), "", uint8(1), "5", uint8(2), "x", "key", "p", false)
	f.Add(uint8(1), "7", uint8(1), "1", uint8(1), "1", uint8(1), "0", uint8(1), "1", uint8(4), "", uint8(0), "", uint8(0), "", "sk", "p", true)
	f.Fuzz(func(t *testing.T,
		ownerK uint8, owner string, fenceK uint8, fence string, verK uint8, ver string,
		writerK uint8, writer string, leaseK uint8, lease string, relK uint8, rel string,
		nameK uint8, name string, dataK uint8, data string, extraKey, extraVal string, sorted bool,
	) {
		c := &Client{partitionKeyName: "key"}
		if sorted {
			c.sortKeyName, c.sortKeyValue = "sk", "sv"
		}
		m := map[string]types.AttributeValue{}
		for k, v := range map[string]types.AttributeValue{
			attrOwnerID: fuzzValue(ownerK, owner), attrFence: fuzzValue(fenceK, fence),
			attrVersion: fuzzValue(verK, ver), attrWriter: fuzzValue(writerK, writer),
			attrLeaseMs: fuzzValue(leaseK, lease), attrReleased: fuzzValue(relK, rel),
			attrOwnerName: fuzzValue(nameK, name), attrData: fuzzValue(dataK, data),
		} {
			if v != nil {
				m[k] = v
			}
		}
		if extraKey != "" {
			m[extraKey] = &types.AttributeValueMemberS{Value: extraVal}
		}
		it, err := c.decode(m) // must not panic
		if err != nil {
			var de *DecodeError
			if !errors.As(err, &de) {
				t.Fatalf("decode error is %T, want *DecodeError", err)
			}
			return
		}
		r := it.rec
		for what, v := range map[string]uint64{"owner": r.Owner, "fence": r.Fence, "version": r.Version, "lease": it.leaseMs} {
			if v < 1 || v > maxInt63 {
				t.Fatalf("accepted %s %d out of 1..2^63-1", what, v)
			}
		}
		if r.Writer > maxInt63 {
			t.Fatalf("accepted writer %d", r.Writer)
		}
		if r.Fence > r.Version {
			t.Fatalf("accepted fence %d > version %d", r.Fence, r.Version)
		}
		for k := range it.extra {
			if c.isReservedAttr(k) {
				t.Fatalf("reserved attribute %q in extra", k)
			}
		}
		// decode(encode(x)) == x.
		back, err := c.decode(c.encode("k", it))
		if err != nil {
			t.Fatalf("re-decode of an encoded item: %v", err)
		}
		if back.rec != it.rec || back.leaseMs != it.leaseMs || back.ownerName != it.ownerName ||
			!bytes.Equal(back.data, it.data) || !maps.EqualFunc(back.extra, it.extra, attrEqual) {
			t.Fatalf("round trip changed the item:\n got %+v\nwant %+v", back, it)
		}
	})
}

// attrEqual compares the attribute kinds extras hold in this fuzz test.
func attrEqual(a, b types.AttributeValue) bool {
	x, ok1 := a.(*types.AttributeValueMemberS)
	y, ok2 := b.(*types.AttributeValueMemberS)
	return ok1 && ok2 && x.Value == y.Value
}
