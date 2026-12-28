/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.RecursiveCopying.Staging

/-!
# Injective signed pointer encoding

Atoms and cells occupy disjoint integer ranges. The cell-address function is injective,
so equality of encoded words retains logical pointer identity, including shared cells.
Original formalization by Jincheng Guu, aided by Codex.
-/
@[expose] public section

namespace Cslib.GarbageCollection.RecursiveCopying.WordStaging

/-- Distinct logical cells have distinct negative car-word addresses. -/
theorem cellAddress_injective : Function.Injective cellAddress := by
  intro a b same
  unfold cellAddress at same
  omega

/-- An atom is encoded by its nonnegative identifier. -/
theorem encodePtr_atom (s : Nat) : encodePtr (.atom s) = (s : Int) := rfl

/-- A cell is encoded by its negative car-word address. -/
theorem encodePtr_cell (a : Nat) : encodePtr (.cell a) = cellAddress a := rfl

/-- Encoding preserves every atom and cell identity. -/
theorem encodePtr_injective : Function.Injective encodePtr := by
  intro p q eq
  cases p with
  | atom s =>
    cases q with
    | atom t =>
      change (s : Int) = (t : Int) at eq
      have same : s = t := by omega
      subst t
      rfl
    | cell b =>
      change (s : Int) = cellAddress b at eq
      have := cellAddress_negative b
      omega
  | cell a =>
    cases q with
    | atom t =>
      change cellAddress a = (t : Int) at eq
      have := cellAddress_negative a
      omega
    | cell b =>
      change cellAddress a = cellAddress b at eq
      have same : a = b := cellAddress_injective eq
      subst b
      rfl

/-- Equal encoded words are exactly equal logical pointers. -/
theorem encodePtr_eq_iff (p q : Ptr) : encodePtr p = encodePtr q ↔ p = q :=
  ⟨fun same => encodePtr_injective same, congrArg encodePtr⟩

end Cslib.GarbageCollection.RecursiveCopying.WordStaging
