/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CyclePolarity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
**Opposite directions on disjoint cycles, with a common single.**
On each side take indices zero through four. The first two participants on A favor the
first assignment; the next two favor the second. The corresponding B participants prefer
the reverse on each cycle. Participant four stays single on each side in both assignments.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, asks for the comparison. The
five-by-five profile, opposite cycles and fixed-single checks are constructed here. -/

namespace MathlibExtTest.GameTheory.Matching.CyclePolarity

open MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.CyclePolarity Finset

private def swapPair : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]

private def partner (second : Bool) (i : Fin 5) : Option (Fin 5) :=
  if i = 4 then none else some (if second then swapPair i else i)

private def assignment (second : Bool) : Fin 5 ≃. Fin 5 where
  toFun := partner second
  invFun := partner second
  inv := by intro x y; revert second x y; decide

private def rank (aSide : Bool) (i : Fin 5) : Option (Fin 5) → ℕ
  | none => if i = 4 then 0 else 2
  | some j => if i = 4 then 1 + j.val else
    let keep := if aSide then i.val < 2 else 2 ≤ i.val
    if j = (if keep then i else swapPair i) then 0
    else if j = (if keep then swapPair i else i) then 1 else 3 + j.val

private def prefs (side : Bool) (i : Fin 5) : StrictTotalOrder (Option (Fin 5)) where
  lt x y := rank side i x < rank side i y
  irrefl x := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total := by
    intro x y ne; apply lt_or_gt_of_ne; intro eq; apply ne
    have inj : ∀ s i x y, rank s i x = rank s i y → x = y := by decide
    exact inj _ _ _ _ eq

private theorem stable (s : Bool) : IsStableSingle (prefs true) (prefs false) (assignment s) := by
  change (∀ i, ¬ rank true i none < rank true i (partner s i)) ∧
    (∀ j, ¬ rank false j none < rank false j (partner s j)) ∧
    ∀ i j, ¬ (rank true i (some j) < rank true i (partner s i) ∧
      rank false j (some i) < rank false j (partner s j))
  revert s; decide

private abbrev perm := alternating (stable false) (stable true)

example : perm.SameCycle 0 1 ∧ perm.SameCycle 2 3 ∧ ¬ perm.SameCycle 0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have m := (Equiv.Perm.SameCycle.refl perm 0).apply_right
    rwa [show perm 0 = 1 by decide] at m
  · have m := (Equiv.Perm.SameCycle.refl perm 2).apply_right
    rwa [show perm 2 = 3 by decide] at m
  · intro m
    have agree := (sameCycle_prefers_iff (stable false) (stable true) m).mp
    change (rank true 0 (partner false 0) < rank true 0 (partner true 0)) →
      rank true 2 (partner false 2) < rank true 2 (partner true 2) at agree
    exact (by decide : ¬ rank true 2 (partner false 2) < rank true 2 (partner true 2))
      (agree (by decide))

example : (partner false 4 = none ∧ partner true 4 = none) ∧ perm 4 = 4 := by
  exact ⟨by decide, (fixed_iff (stable false) (stable true) 4).mpr (by decide)⟩

example : (univ.filter fun i => rank true i (partner false i) < rank true i (partner true i)) =
    ({0, 1} : Finset (Fin 5)) ∧
    (univ.filter fun j => rank false j (partner false j) < rank false j (partner true j)) =
      ({2, 3} : Finset (Fin 5)) := by decide

end MathlibExtTest.GameTheory.Matching.CyclePolarity
