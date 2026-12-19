/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Std.Data.TreeMap.Basic

/-!
# Retroactive update histories

A finite history maps distinct timestamps to updates. Replaying them in increasing time order
specifies the state of the abstract data type; an update that is illegal in its input state
returns `none`. This is a reference semantics, not a claim about efficient implementation.

## References

* E. D. Demaine, J. Iacono and S. Langerman, *Retroactive data structures*, ACM Transactions on
  Algorithms 3 (2007), article 13, §§2.1–2.4.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.RetroactiveHistory

universe u v w

/-- A request to a partially (`false`) or fully (`true`) retroactive structure. Both allow
past edits and present queries; only the full interface can query a specified past time.
The last index is the type of the response. -/
inductive Request (Time : Type u) (Update : Type v) (State : Type w) : Bool → Type w →
    Type (max u v (w + 1)) where
  /-- Insert an update at a vacant timestamp. The response to a successful edit is `PUnit`. -/
  | insert {full : Bool} (time : Time) (update : Update) : Request Time Update State full PUnit
  /-- Delete the update at an occupied timestamp. A successful edit responds with `PUnit`. -/
  | erase {full : Bool} (time : Time) : Request Time Update State full PUnit
  /-- Apply `read` to the present state, after replaying every update. -/
  | query {full : Bool} {α : Type w} (read : State → α) : Request Time Update State full α
  /-- Apply `read` to the state after all updates at or before `time`. Only the full interface
  admits this request. -/
  | queryAt {α : Type w} (time : Time) (read : State → α) : Request Time Update State true α

variable {Time : Type u} {Update : Type v} {State : Type w} [Ord Time]

/-- Execute a request against any finite history of timestamped updates. To replay a history,
start at `initial` and apply `step` in increasing timestamp order. A value `step s u = none`
means that update `u` is illegal in state `s` and stops the replay.

Insertion succeeds exactly when its timestamp is vacant and the edited history replays.
Deletion succeeds exactly when its timestamp is occupied and the edited history replays.
Success returns `(edited, PUnit.unit)`: later updates can make an edit fail, and removing
an illegal update can repair an invalid history. A present query requires the whole history
to replay. A historical query requires only the updates at or before its cutoff to replay;
an illegal later update does not affect its answer. A successful query returns the original
history paired with `read` applied to the replayed state. Failed requests return `none`.

Source: Demaine, Iacono and Langerman, *Retroactive data structures*, §§2.1–2.4. -/
def run [Std.TransOrd Time] [Std.LawfulEqOrd Time] {full : Bool} {α : Type w}
    (initial : State) (step : State → Update → Option State)
    (history : Std.TreeMap Time Update) (request : Request Time Update State full α) :
    Option (Std.TreeMap Time Update × α) :=
  let replay (entries : Std.TreeMap Time Update) (through : Option Time) : Option State :=
    entries.foldlM (fun s t update ↦
      if through.any (fun cut ↦ compare t cut == .gt) then some s else step s update) initial
  match request with
  | .insert t update =>
    if history.contains t then none else
      let edited := history.insert t update
      (replay edited none).map (fun _ ↦ (edited, .unit))
  | .erase t =>
    if history.contains t then
      let edited := history.erase t
      (replay edited none).map (fun _ ↦ (edited, .unit))
    else none
  | .query read => (replay history none).map (fun state ↦ (history, read state))
  | .queryAt t read => (replay history (some t)).map (fun state ↦ (history, read state))

end Cslib.Algorithms.Lean.RetroactiveHistory
