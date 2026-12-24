/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.RecursiveCopying.Basic

/-!
# Executable recursive copying

`copy` is a fuel-bounded, car-before-cdr copier. Every successful run satisfies the abstract
`Collect` relation and preserves tree contents under its old-region hypotheses. Fuel bounds
recursion depth; repeated visits to a shared new cell allocate separate copies.
-/

@[expose] public section

namespace Cslib.GarbageCollection.RecursiveCopying

/-- The resulting heap, first unused destination address and returned pointer. -/
structure CopyResult where
  /-- Destination heap after the copying run. -/
  heap : Heap
  /-- First unused destination address. -/
  next : Nat
  /-- Returned atom or copied cell pointer. -/
  root : Ptr

/-- Executable, fuel-bounded recursive copying into a fresh destination region.
Fuel bounds recursion depth, not the number of allocations; sharing is expanded.
With positive fuel, a cell below `mark` is returned unchanged without reading `src`.
The run returns `none` when fuel runs out, when a cell at or above `mark` is missing
from `src`, or when the allocation frontier is occupied or below `mark`. -/
def copy (src : Heap) (mark : Nat) : Nat → Heap → Nat → Ptr → Option CopyResult
  | 0, _, _, _ => none
  | _fuel + 1, h, next, .atom s => some ⟨h, next, .atom s⟩
  | fuel + 1, h, next, .cell a =>
    if a < mark then some ⟨h, next, .cell a⟩ else
      match src a with
      | none => none
      | some (p, q) =>
        match copy src mark fuel h next p with
        | none => none
        | some rp =>
          match copy src mark fuel rp.heap rp.next q with
          | none => none
          | some rq =>
            if rq.heap rq.next = none ∧ mark ≤ rq.next then
              some ⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩
            else none

/-- Every successful executable run is an execution of the recursive copying relation. -/
theorem copy_collect {src : Heap} {mark fuel next : Nat} {h : Heap} {p : Ptr} {r : CopyResult}
    (hr : copy src mark fuel h next p = some r) :
    Collect src mark h p r.heap r.root := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at hr
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at hr
      cases hr
      exact .atom h s
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, ite_eq_left ha, Option.some.injEq] at hr
        cases hr
        exact .old h a ha
      · cases hc : src a with
        | none => simp [copy, ha, hc] at hr
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at hr
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at hr
            | some rq =>
              by_cases hf : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, ite_eq_right ha, hc, hp, hq, ite_eq_left hf,
                  Option.some.injEq] at hr
                cases hr
                exact .copy (by omega) hc (ih hp) (ih hq) hf.1 hf.2
              · simp [copy, ha, hc, hp, hq, hf] at hr

/-- Under old-region closure and source/destination agreement, every successful executable
copying run preserves the finite tree represented by its source pointer. -/
theorem copy_preserves {src : Heap} {mark : Nat}
    (closed : OldClosed src mark) {fuel next : Nat} {h : Heap} {p : Ptr} {r : CopyResult}
    (run : copy src mark fuel h next p = some r)
    (agree : OldAgree src h mark) {v : Value} (hv : Represents src p v) :
    Represents r.heap r.root v :=
  collect_preserves closed (copy_collect run) agree hv

end Cslib.GarbageCollection.RecursiveCopying
