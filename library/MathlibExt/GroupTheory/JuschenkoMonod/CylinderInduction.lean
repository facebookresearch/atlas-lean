/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.CycleSplitting
public import MathlibExt.GroupTheory.JuschenkoMonod.WordCylinders

/-! # Generating longer centered cylinders

To extend a centered interval by one coordinate at each end, intersect two shorter
intervals shifted in opposite directions. Their common core has five disjoint translates,
so the five-level commutator reduces the new generator to two at the preceding radius.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

private abbrev T := restrictedShift thueMorseSubshift 1

/-- A subgroup containing all radius-four consecutive cylinder cycles contains those on
every centered cylinder of radius `k + 4` in the two-sided Thue–Morse shift. -/
theorem consecutiveCycle_centered (H : Subgroup (alternatingFullGroup
    (restrictedShift thueMorseSubshift 1)))
    (base : ∀ y, consecutiveCycle (restrictedShift thueMorseSubshift 1) (wordCylinder y (-4) 4) ∈ H)
    (k : ℕ) (y : thueMorseSubshift.carrier) :
    consecutiveCycle (restrictedShift thueMorseSubshift 1)
      (wordCylinder y (-(k + 4 : ℤ)) (k + 4)) ∈ H := by
  induction k generalizing y with
  | zero => simpa using base y
  | succ k ih =>
    let s := (k : ℤ) + 4
    let A := wordCylinder y (-s - 1) (s - 1)
    let B := wordCylinder y (-s + 1) (s + 1)
    let P := wordCylinder y (-s + 1) (s - 1)
    have sa : A ⊆ P := fun _ h i hl hr => h i (by omega) hr
    have sb : B ⊆ P := fun _ h i hl hr => h i hl (by omega)
    have he : A ∩ B = wordCylinder y (-(k.succ + 4 : ℤ)) (k.succ + 4) := by
      ext x
      constructor
      · rintro ⟨hA, hB⟩ i hl hr
        by_cases h : i ≤ s - 1
        · exact hA i (by dsimp [s]; omega) h
        · exact hB i (by dsimp [s] at *; omega) (by dsimp [s]; omega)
      · intro h
        exact ⟨fun i hl hr => h i (by dsimp [s] at *; omega) (by dsimp [s] at *; omega),
          fun i hl hr => h i (by dsimp [s] at *; omega) (by dsimp [s] at *; omega)⟩
    rw [← he]
    apply consecutiveCycle_inter_mem T H (wordCylinder_clopen ..) (wordCylinder_clopen ..)
      (wordCylinder_clopen ..) sa sb
    · intro i j hij
      simp only [T, restrictedShift_zpow]
      apply wordCylinder_disjoint
      · dsimp [s]; omega
      · intro h
        exact hij (Fin.ext (by omega))
      · omega
    · change consecutiveCycle T ((T ^ (-1 : ℤ)) '' wordCylinder y (-s - 1) (s - 1)) ∈ H
      rw [restrictedShift_zpow, wordCylinder_shift, show -s - 1 - (-1) = -s by omega,
        show s - 1 - (-1) = s by omega]
      exact ih _
    · change consecutiveCycle T ((T ^ (1 : ℤ)) '' wordCylinder y (-s + 1) (s + 1)) ∈ H
      rw [restrictedShift_zpow, wordCylinder_shift, show -s + 1 - 1 = -s by omega,
        show s + 1 - 1 = s by omega]
      exact ih _

end MathlibExt.GroupTheory.JuschenkoMonod
