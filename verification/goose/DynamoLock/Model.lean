/-
The Go core (`internal/core/core.go`) as plain Lean functions, one per Go
function, over the structures Goose generates for its types.

Each definition follows the Go code's control flow and calls the same
helpers in the same order, so that the proof that a Go function returns its
model (`DynamoLock/Proof/Core.lean`) needs the callees only through their own
specs. The properties of the protocol are then proved about these functions
(`DynamoLock/Proof/Props.lean`), which no longer mention the Go semantics.

Comparisons are on `uint.Z` and arithmetic is `w64` (wrapping), as Goose
translates `uint64` operations.
-/
module

public import DynamoLock.Code.cirello_io.dynamolock.v5.internal.core

@[expose] public section

noncomputable section

namespace Perennial
namespace DynamoLock.M

variable [GooseExts]

local notation "Cfg" => cirello_io.dynamolock.v5.internal.core.Config
local notation "Rec" => cirello_io.dynamolock.v5.internal.core.Record
local notation "Snt" => cirello_io.dynamolock.v5.internal.core.Sent
local notation "Obs" => cirello_io.dynamolock.v5.internal.core.Observation
local notation "St" => cirello_io.dynamolock.v5.internal.core.State
local notation "Ev" => cirello_io.dynamolock.v5.internal.core.Event
local notation "Cmd" => cirello_io.dynamolock.v5.internal.core.Command
local notation "Res" => cirello_io.dynamolock.v5.internal.core.Result
local notation "Cfg.mk_" => @cirello_io.dynamolock.v5.internal.core.Config.mk _
local notation "Rec.mk_" => @cirello_io.dynamolock.v5.internal.core.Record.mk _
local notation "Snt.mk_" => @cirello_io.dynamolock.v5.internal.core.Sent.mk _
local notation "Obs.mk_" => @cirello_io.dynamolock.v5.internal.core.Observation.mk _
local notation "St.mk_" => @cirello_io.dynamolock.v5.internal.core.State.mk _
local notation "Ev.mk_" => @cirello_io.dynamolock.v5.internal.core.Event.mk _
local notation "Cmd.mk_" => @cirello_io.dynamolock.v5.internal.core.Command.mk _
local notation "Res.mk_" => @cirello_io.dynamolock.v5.internal.core.Result.mk _


/-! ### Variant tags -/

abbrev kIdle : w64 := 0
abbrev kReading : w64 := 1
abbrev kWaiting : w64 := 2
abbrev kWriting : w64 := 3
abbrev kResolving : w64 := 4
abbrev kHolding : w64 := 5
abbrev kRenewing : w64 := 6
abbrev kRenewResolving : w64 := 7
abbrev kReleasing : w64 := 8

abbrev evAcquire : w64 := 0
abbrev evReadDone : w64 := 1
abbrev evReadFailed : w64 := 2
abbrev evCasOk : w64 := 3
abbrev evCasConflict : w64 := 4
abbrev evCasUnknown : w64 := 5
abbrev evWake : w64 := 6
abbrev evRenew : w64 := 7
abbrev evRelease : w64 := 8

abbrev cNothing : w64 := 0
abbrev cRead : w64 := 1
abbrev cCas : w64 := 2
abbrev cSleepUntil : w64 := 3
abbrev cAcquired : w64 := 4
abbrev cNotAcquired : w64 := 5
abbrev cLost : w64 := 6
abbrev cReleased : w64 := 7
abbrev cNotReleased : w64 := 8
abbrev cExpired : w64 := 9

abbrev readAbsent : w64 := 0
abbrev readFound : w64 := 1
abbrev readError : w64 := 2
abbrev putApplied : w64 := 0
abbrev putCheckFailedNoItem : w64 := 1
abbrev putCheckFailedItem : w64 := 2
abbrev putOtherError : w64 := 3
abbrev maxWordV : w64 := 9223372036854775807

abbrev maxLeaseMs : w64 := 3600000
abbrev million : w64 := 1000000

/-! ### Constructors -/

def zSent : Snt := zeroValDef
def zObs : Obs := zeroValDef
def zRecord : Rec := zeroValDef

def mkIdle : St :=
  St.mk_ 0 0 false false zObs false zSent 0 0 0 zSent false

def mkReading (deadline : w64) (noWait hasPrev : Bool) (prev : Obs) (hasPending : Bool)
    (pending : Snt) : St :=
  St.mk_ kReading deadline noWait hasPrev prev hasPending pending 0 0 0 zSent false

def mkWaiting (deadline : w64) (noWait : Bool) (obs : Obs) (hasPending : Bool)
    (pending : Snt) : St :=
  St.mk_ kWaiting deadline noWait true obs hasPending pending 0 0 0 zSent false

def mkWriting (kind deadline : w64) (noWait : Bool) (fence : w64) (cur : Snt) (hasPending : Bool)
    (pending : Snt) : St :=
  St.mk_ kind deadline noWait false zObs hasPending pending fence 0 0 cur false

def mkHolding (fence version leaseStart : w64) (hasPending : Bool) (pending : Snt) : St :=
  St.mk_ kHolding 0 false false zObs hasPending pending fence version leaseStart zSent false

def mkRenewing (kind fence version leaseStart : w64) (cur : Snt) (hasPending : Bool)
    (pending : Snt) (release : Bool) : St :=
  St.mk_ kind 0 false false zObs hasPending pending fence version leaseStart cur release

def mkReleasing : St :=
  St.mk_ kReleasing 0 false false zObs false zSent 0 0 0 zSent false

def cmd (kind : w64) : Cmd := Cmd.mk_ kind false 0 zRecord 0 0 false

def cmdCas (hasExpect : Bool) (expect : w64) (rec : Rec) : Cmd :=
  Cmd.mk_ cCas hasExpect expect rec 0 0 false

def res (s : St) (c : Cmd) : Res := Res.mk_ s c

/-! ### Helpers -/

def hasNext (v : w64) : Bool := Decidable.decide (v + 1 ≠ 0)

def writtenBy (me : w64) (r : Rec) (s : Snt) : Bool :=
  Decidable.decide (r.Owner' = me) && !r.Released' && Decidable.decide (r.Writer' = s.Nonce')

def ownWrite (me : w64) (r : Rec) (cur : Snt) (hasPending : Bool) (pending : Snt) :
    Bool × w64 :=
  if writtenBy me r cur then (true, cur.At')
  else if hasPending && writtenBy me r pending then (true, pending.At')
  else (false, 0)

def observe (present : Bool) (r : Rec) (hasPrev : Bool) (prev : Obs) (now : w64) :
    Obs :=
  let hasVersion := present
  let version := if present then r.Version' else 0
  let released := if present then r.Released' else true
  let t := if hasPrev && Decidable.decide (prev.HasVersion' = hasVersion) &&
      Decidable.decide (prev.Version' = version) then prev.At' else now
  Obs.mk_ hasVersion version released t

def mayWrite (cfg : Cfg) (obs : Obs) (now : w64) : Bool :=
  obs.Released' || (Decidable.decide (uint.Z obs.At' ≤ uint.Z now) &&
    Decidable.decide (uint.Z cfg.Lease' ≤ uint.Z (now - obs.At')))

def wakeAt (cfg : Cfg) (obs : Obs) (deadline now : w64) : w64 :=
  let leaseEnd := if uint.Z obs.At' ≤ uint.Z deadline ∧
      uint.Z cfg.Lease' ≤ uint.Z (deadline - obs.At') then obs.At' + cfg.Lease' else deadline
  if uint.Z now ≤ uint.Z leaseEnd ∧ uint.Z cfg.Poll' < uint.Z (leaseEnd - now) then now + cfg.Poll'
  else leaseEnd

def sleepUntil (u : w64) : Cmd := Cmd.mk_ cSleepUntil false 0 zRecord u 0 false

def decideW (cfg : Cfg) (me deadline : w64) (noWait : Bool) (obs : Obs)
    (hasPending : Bool) (pending : Snt) (now nonce : w64) : Res :=
  if uint.Z deadline < uint.Z now then res mkIdle (cmd cNotAcquired)
  else if mayWrite cfg obs now then
    if obs.HasVersion' ∧ hasNext obs.Version' = false then res mkIdle (cmd cNotAcquired)
    else
      let v : w64 := if obs.HasVersion' then obs.Version' + 1 else 1
      res (mkWriting kWriting deadline noWait v (Snt.mk_ nonce now) hasPending pending)
        (cmdCas obs.HasVersion' obs.Version' (Rec.mk_ me v v false nonce))
  else if noWait then res mkIdle (cmd cNotAcquired)
  else res (mkWaiting deadline noWait obs hasPending pending)
    (sleepUntil (wakeAt cfg obs deadline now))

def acquired (fence : w64) : Cmd := Cmd.mk_ cAcquired false 0 zRecord 0 fence false

def hold (r : Rec) (t : w64) : Res :=
  res (mkHolding r.Fence' r.Version' t false zSent) (acquired r.Fence')

def read (deadline : w64) (noWait hasPrev : Bool) (prev : Obs) (hasPending : Bool)
    (pending : Snt) (now : w64) : Res :=
  if uint.Z deadline < uint.Z now then res mkIdle (cmd cNotAcquired)
  else res (mkReading deadline noWait hasPrev prev hasPending pending) (cmd cRead)

def sessionWrite (me fence version : w64) (released : Bool) (nonce : w64) : Rec :=
  Rec.mk_ me fence version released nonce

def releaseHeld (me fence version leaseStart : w64) (hasPending : Bool) (pending : Snt)
    (nonce : w64) : Res :=
  if hasNext version then
    res mkReleasing (cmdCas true version (sessionWrite me fence (version + 1) true nonce))
  else res (mkHolding fence version leaseStart hasPending pending) (cmd cNothing)

def held (me fence version leaseStart : w64) (hasPending : Bool) (pending : Snt)
    (release : Bool) (nonce : w64) : Res :=
  if release then releaseHeld me fence version leaseStart hasPending pending nonce
  else res (mkHolding fence version leaseStart hasPending pending) (cmd cNothing)

def abandon (release : Bool) : Res :=
  if release then res mkIdle (cmd cNotReleased) else res mkIdle (cmd cExpired)

def bump (v : w64) : w64 := if hasNext v then v + 1 else v

def lost : Res := res mkIdle (cmd cLost)

def isValid (cfg : Cfg) (s : St) (now : w64) : Bool :=
  if s.Kind' = kHolding ∨ s.Kind' = kRenewing ∨ s.Kind' = kRenewResolving then
    Decidable.decide (uint.Z s.LeaseStart' ≤ uint.Z now) &&
      Decidable.decide (uint.Z (now - s.LeaseStart') ≤ uint.Z cfg.Hold')
  else false

def isHolder (s : St) : Bool :=
  Decidable.decide (s.Kind' = kHolding) || Decidable.decide (s.Kind' = kRenewing) ||
    Decidable.decide (s.Kind' = kRenewResolving)

/-! ### Transitions -/

def stepHolding (me : w64) (s : St) (ev : Ev) (now nonce : w64) : Res :=
  if ev.Kind' = evRenew then
    if hasNext s.Version' then
      res (mkRenewing kRenewing s.Fence' s.Version' s.LeaseStart' (Snt.mk_ nonce now)
          s.HasPending' s.Pending' false)
        (cmdCas true s.Version' (sessionWrite me s.Fence' (s.Version' + 1) false nonce))
    else res s (cmd cNothing)
  else if ev.Kind' = evRelease then
    releaseHeld me s.Fence' s.Version' s.LeaseStart' s.HasPending' s.Pending' nonce
  else res s (cmd cNothing)

def stepRenewing (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) : Res :=
  if ev.Kind' = evCasOk then
    held me s.Fence' (bump s.Version') s.Cur'.At' s.HasPending' s.Pending' s.Release' nonce
  else if ev.Kind' = evCasConflict then
    if !ev.Present' || ev.Rec'.Fence' ≠ s.Fence' then lost
    else
      let ow := ownWrite me ev.Rec' s.Cur' s.HasPending' s.Pending'
      if ow.1 then held me s.Fence' ev.Rec'.Version' ow.2 false zSent s.Release' nonce
      else if ev.Rec'.Owner' = me ∧ !ev.Rec'.Released' then
        held me s.Fence' ev.Rec'.Version' s.LeaseStart' s.HasPending' s.Pending' s.Release' nonce
      else lost
  else if ev.Kind' = evCasUnknown then
    if !isValid cfg s now then abandon s.Release'
    else res (mkRenewing kRenewResolving s.Fence' s.Version' s.LeaseStart' s.Cur' s.HasPending'
      s.Pending' s.Release') (cmd cRead)
  else if ev.Kind' = evRelease then
    res (mkRenewing kRenewing s.Fence' s.Version' s.LeaseStart' s.Cur' s.HasPending' s.Pending'
      true) (cmd cNothing)
  else res s (cmd cNothing)

def stepRenewResolving (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) :
    Res :=
  if ev.Kind' = evReadDone then
    if !ev.Present' || ev.Rec'.Owner' ≠ me || ev.Rec'.Fence' ≠ s.Fence' || ev.Rec'.Released' then
      lost
    else if ev.Rec'.Version' = s.Version' then
      held me s.Fence' s.Version' s.LeaseStart' true s.Cur' s.Release' nonce
    else
      let ow := ownWrite me ev.Rec' s.Cur' s.HasPending' s.Pending'
      if ow.1 then held me s.Fence' ev.Rec'.Version' ow.2 false zSent s.Release' nonce
      else held me s.Fence' ev.Rec'.Version' s.LeaseStart' s.HasPending' s.Pending' s.Release' nonce
  else if ev.Kind' = evReadFailed then
    if !isValid cfg s now then abandon s.Release' else res s (cmd cRead)
  else if ev.Kind' = evRelease then
    res (mkRenewing kRenewResolving s.Fence' s.Version' s.LeaseStart' s.Cur' s.HasPending'
      s.Pending' true) (cmd cNothing)
  else res s (cmd cNothing)

def released (applied : Bool) : Cmd := Cmd.mk_ cReleased false 0 zRecord 0 0 applied

def stepReleasing (s : St) (ev : Ev) : Res :=
  if ev.Kind' = evCasOk then res mkIdle (released true)
  else if ev.Kind' = evCasConflict ∨ ev.Kind' = evCasUnknown then res mkIdle (cmd cReleased)
  else res s (cmd cNothing)

def stepReading (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) : Res :=
  if ev.Kind' = evReadDone then
    if ev.Present' && s.HasPending' && writtenBy me ev.Rec' s.Pending' then hold ev.Rec' s.Pending'.At'
    else decideW cfg me s.Deadline' s.NoWait' (observe ev.Present' ev.Rec' s.HasPrev' s.Prev' now)
      s.HasPending' s.Pending' now nonce
  else if ev.Kind' = evReadFailed then
    read s.Deadline' s.NoWait' s.HasPrev' s.Prev' s.HasPending' s.Pending' now
  else res s (cmd cNothing)

def stepWaiting (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) : Res :=
  if ev.Kind' = evWake then
    if mayWrite cfg s.Prev' now || Decidable.decide (uint.Z s.Deadline' < uint.Z now) then
      decideW cfg me s.Deadline' s.NoWait' s.Prev' s.HasPending' s.Pending' now nonce
    else read s.Deadline' s.NoWait' true s.Prev' s.HasPending' s.Pending' now
  else res s (cmd cNothing)

def stepWriting (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) : Res :=
  if ev.Kind' = evCasOk then res (mkHolding s.Fence' s.Fence' s.Cur'.At' false zSent) (acquired s.Fence')
  else if ev.Kind' = evCasConflict then
    if ev.Present' ∧ (ownWrite me ev.Rec' s.Cur' s.HasPending' s.Pending').1 then
      hold ev.Rec' (ownWrite me ev.Rec' s.Cur' s.HasPending' s.Pending').2
    else decideW cfg me s.Deadline' s.NoWait' (observe ev.Present' ev.Rec' false zObs now)
      s.HasPending' s.Pending' now nonce
  else if ev.Kind' = evCasUnknown then
    if uint.Z s.Deadline' < uint.Z now then res mkIdle (cmd cNotAcquired)
    else res (mkWriting kResolving s.Deadline' s.NoWait' s.Fence' s.Cur' s.HasPending' s.Pending')
      (cmd cRead)
  else res s (cmd cNothing)

def stepResolving (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) : Res :=
  if ev.Kind' = evReadDone then
    if ev.Present' ∧ (ownWrite me ev.Rec' s.Cur' s.HasPending' s.Pending').1 then
      hold ev.Rec' (ownWrite me ev.Rec' s.Cur' s.HasPending' s.Pending').2
    else decideW cfg me s.Deadline' s.NoWait' (observe ev.Present' ev.Rec' false zObs now)
      true s.Cur' now nonce
  else if ev.Kind' = evReadFailed then
    if uint.Z s.Deadline' < uint.Z now then res mkIdle (cmd cNotAcquired) else res s (cmd cRead)
  else res s (cmd cNothing)

def step (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) : Res :=
  if s.Kind' = kIdle then
    if ev.Kind' = evAcquire then read ev.Deadline' ev.NoWait' false zObs false zSent now
    else res s (cmd cNothing)
  else if s.Kind' = kReading then stepReading cfg me s ev now nonce
  else if s.Kind' = kWaiting then stepWaiting cfg me s ev now nonce
  else if s.Kind' = kWriting then stepWriting cfg me s ev now nonce
  else if s.Kind' = kResolving then stepResolving cfg me s ev now nonce
  else if s.Kind' = kHolding then stepHolding me s ev now nonce
  else if s.Kind' = kRenewing then stepRenewing cfg me s ev now nonce
  else if s.Kind' = kRenewResolving then stepRenewResolving cfg me s ev now nonce
  else if s.Kind' = kReleasing then stepReleasing s ev
  else res s (cmd cNothing)

/-! ### Configuration arithmetic -/

def holdWindow (lease pause ppm : w64) : w64 × Bool :=
  if uint.Z million ≤ uint.Z ppm ∨ lease = 0 ∨ uint.Z maxLeaseMs < uint.Z lease ∨
      uint.Z lease < uint.Z pause then (0, false)
  else
    let budget := (lease - 1) * (million - ppm) * million
    let pauseCost := pause * ((million - ppm) * (million + ppm))
    if uint.Z budget < uint.Z pauseCost then (0, false)
    else
      let n := (budget - pauseCost) / ((million + ppm) * million)
      if n = 0 then (0, false) else (n - 1, true)

def heartbeatFits (heartbeat rpc ppm hold : w64) : Bool :=
  if uint.Z million ≤ uint.Z ppm ∨ uint.Z maxLeaseMs < uint.Z heartbeat ∨
      uint.Z maxLeaseMs < uint.Z rpc ∨ uint.Z maxLeaseMs < uint.Z hold then false
  else
    let spacing := if uint.Z heartbeat < uint.Z rpc then rpc else heartbeat
    let timers := spacing + rpc
    let raw := (timers * million + (million - ppm) - 1) / (million - ppm)
    Decidable.decide (uint.Z raw < uint.Z hold)

def conditionHolds (hasExpect : Bool) (expect : w64) (present : Bool) (current : Rec) : Bool :=
  if !hasExpect then !present else present && Decidable.decide (current.Version' = expect)

def recordValid (r : Rec) : Bool :=
  Decidable.decide (1 ≤ uint.Z r.Owner') && Decidable.decide (1 ≤ uint.Z r.Fence') &&
    Decidable.decide (1 ≤ uint.Z r.Version') && Decidable.decide (uint.Z r.Fence' ≤ uint.Z r.Version') &&
    Decidable.decide (uint.Z r.Owner' ≤ uint.Z maxWordV) && Decidable.decide (uint.Z r.Fence' ≤ uint.Z maxWordV) &&
    Decidable.decide (uint.Z r.Version' ≤ uint.Z maxWordV) && Decidable.decide (uint.Z r.Writer' ≤ uint.Z maxWordV)

def readEvent (outcome : w64) (rc : Rec) : Ev :=
  if outcome = readAbsent then Ev.mk_ evReadDone 0 false false zRecord
  else if outcome = readFound then Ev.mk_ evReadDone 0 false true rc
  else Ev.mk_ evReadFailed 0 false false zRecord

def casEvent (outcome : w64) (hasExpect : Bool) (expect : w64) (rc : Rec) : Ev :=
  if outcome = putApplied then Ev.mk_ evCasOk 0 false false zRecord
  else if outcome = putCheckFailedNoItem then
    if !hasExpect then Ev.mk_ evCasUnknown 0 false false zRecord
    else Ev.mk_ evCasConflict 0 false false zRecord
  else if outcome = putCheckFailedItem then
    if conditionHolds hasExpect expect true rc then Ev.mk_ evCasUnknown 0 false false zRecord
    else Ev.mk_ evCasConflict 0 false true rc
  else Ev.mk_ evCasUnknown 0 false false zRecord

def fence (s : St) : w64 × Bool := if isHolder s then (s.Fence', true) else (0, false)

end DynamoLock.M
end Perennial
