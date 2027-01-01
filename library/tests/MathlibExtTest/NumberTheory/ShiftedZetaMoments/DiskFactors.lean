/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.DiskFactors
import Mathlib.Tactic.NormNum

/-! # Tests for finite zero removal -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Metric

-- The constant function attains the boundary bound with no zeros.
example : ∃ Z : Finset ℂ, Z = ∅ ∧
    (∑ z ∈ Z, analyticOrderNatAt (fun _ => (1 : ℂ)) z) = 0 := by
  obtain ⟨Z, hZ, _, _⟩ := exists_disk_zeros (f := fun _ => (1 : ℂ)) (c := 0)
    (r := 1) (R := 2) (M := 1) (by norm_num) (by norm_num) le_rfl
    (fun _ _ => analyticAt_const) one_ne_zero (by simp)
  have he : Z = ∅ := by ext; simp [hZ]
  exact ⟨Z, he, by simp [he]⟩

-- Removing a double zero leaves a unit at zero.
example : ∃ g : ℂ → ℂ, g 0 ≠ 0 ∧ ∀ z, z ^ 2 = z ^ 2 * g z := by
  have ho : analyticOrderAt (fun z : ℂ => z ^ 2) 0 = 2 := by
    simpa using! analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := 0) (n := 2)
  obtain ⟨g, _, hg, he⟩ := exists_remove_zeros (f := fun z => z ^ 2)
    (Z := {0}) (U := Set.univ) (fun _ _ => by fun_prop) (by simp [ho])
  exact ⟨g, hg 0 (by simp), fun z => by simpa [analyticOrderNatAt, ho] using he z⟩

example (s : ℂ) (hs : s ≠ 1) :
    logDeriv (fun z => (z - 1) ^ 2) s = 2 / (s - 1) := by
  simpa using logDeriv_remove_zeros (f := fun z => (z - 1) ^ 2) (Z := {1})
    (n := fun _ => 2) (g := fun _ => 1) (s := s) (by simp) (by fun_prop)
    (pow_ne_zero _ (sub_ne_zero.mpr hs))

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
