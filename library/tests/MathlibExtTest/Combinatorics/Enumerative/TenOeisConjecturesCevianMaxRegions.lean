/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesCevianMaxRegions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Enumerative.TenOeisConjecturesCevianMaxRegions

open Set

private def IsCevian (A B C : ℝ × ℝ) (c : Set (ℝ × ℝ)) : Prop :=
  (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨
    (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
    ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P

private theorem rightTriangle :
    AffineIndependent ℝ (![(0, 0), (1, 0), (0, 1)] : Fin 3 → ℝ × ℝ) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hv
  change w 0 • ((0, 0) : ℝ × ℝ) + w 1 • ((1, 0) : ℝ × ℝ) +
    w 2 • ((0, 1) : ℝ × ℝ) = 0 at hv
  have h₁ : w 1 = 0 := by
    simpa using congrArg Prod.fst hv
  have h₂ : w 2 = 0 := by
    simpa using congrArg Prod.snd hv
  have h₀ : w 0 = 0 := by simpa [Fin.sum_univ_three, h₁, h₂] using hw
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

example :
    ∃ c : Fin 3 → Set (ℝ × ℝ), (∀ i, IsCevian (0, 0) (1, 0) (0, 1) (c i)) ∧
      Nat.card (ConnectedComponents
        ↥(interior (convexHull ℝ {(0, 0), (1, 0), (0, 1)}) \ ⋃ i, c i)) = 7 := by
  have hm := (MetaMathlibExt.cevian_max_regions (0, 0) (1, 0) (0, 1) rightTriangle 3).1
  have hceil : ⌈(((3 : ℕ) : ℚ) + 1) * (((3 : ℕ) : ℚ) + 2) / 3⌉₊ = 7 :=
    (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  rw [hceil] at hm
  exact hm

example (A B C : ℝ × ℝ) (h : AffineIndependent ℝ ![A, B, C])
    (c : Fin 4 → Set (ℝ × ℝ)) (hc : ∀ i, IsCevian A B C (c i)) :
    Nat.card (ConnectedComponents ↥(interior (convexHull ℝ {A, B, C}) \ ⋃ i, c i)) ≤ 10 := by
  have hm := (MetaMathlibExt.cevian_max_regions A B C h 4).2 ⟨c, hc, rfl⟩
  have hceil : ⌈(((4 : ℕ) : ℚ) + 1) * (((4 : ℕ) : ℚ) + 2) / 3⌉₊ = 10 :=
    (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  simpa only [hceil] using hm

end MathlibExtTest.Combinatorics.Enumerative.TenOeisConjecturesCevianMaxRegions
