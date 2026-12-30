/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchinzelTotallyReal
import Mathlib.Tactic.NormNum

namespace SchinzelTotallyRealTest
open Polynomial
open scoped goldenRatio

-- Squaring the golden-ratio quadratic gives a reducible, repeated-root equality case.
example : let q := (X ^ 2 - X - 1 : ℤ[X]); let p := q ^ 2
    φ ^ p.natDegree ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 ∧
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 = φ ^ p.natDegree := by
  let q := (X ^ 2 - X - 1 : ℤ[X]); let p := q ^ 2
  have qm : q.Monic := by
    change (X ^ 2 - X - 1 : ℤ[X]).Monic
    apply Monic.sub_of_left; · apply Monic.sub_of_left (monic_X_pow _); simp
    · rw [degree_one, degree_sub_eq_left_of_degree_lt (by simp)]; simp
  have qd : q.natDegree = 2 := by
    dsimp [q]; rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt]
    all_goals simp [natDegree_sub_eq_left_of_natDegree_lt (show (X : ℤ[X]).natDegree <
      (X ^ 2 : ℤ[X]).natDegree by simp)]
  have pd : p.natDegree = 4 := by simp [p, natDegree_pow, qd]
  obtain ⟨roots, measure⟩ := schinzel_totally_real_mahlerMeasure_sharp
  change q.aroots ℂ = _ at roots; change (q.map _).mahlerMeasure = _ at measure
  change φ ^ p.natDegree ≤ _ ∧ _ = φ ^ p.natDegree
  constructor
  · apply schinzel_totally_real_mahlerMeasure p (qm.pow _) (by omega)
    · intro z hz; change z ∈ (q ^ 2).aroots ℂ at hz
      rw [aroots_pow, roots] at hz; simp at hz
      rcases hz with rfl | rfl <;> simp
    all_goals norm_num [p, q]
  · rw [pd, show (p.map (Int.castRingHom ℂ)).mahlerMeasure = _ from
        (by simp [p, mahlerMeasure_mul, pow_two, measure] : _ = φ * φ)]; ring

-- Dropping the exclusion at 1 would admit X-1, which has measure one.
example : ((X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 < φ := by
  have h : ((X - 1 : ℤ[X]).map (Int.castRingHom ℂ)) = X - C (1 : ℂ) := by simp
  rw [h, mahlerMeasure_X_sub_C]; simpa using Real.one_lt_goldenRatio

end SchinzelTotallyRealTest
