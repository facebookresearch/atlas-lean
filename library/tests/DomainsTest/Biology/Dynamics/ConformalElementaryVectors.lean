/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ConformalElementaryVectors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for conformal sums of elementary vectors

Two examples. In the planar cone `3 x₀ + x₁ ≥ 0, -x₀ + x₁ ≥ 0`, the vector `(0, 1)` is conformally
non-decomposable and does not span an extreme ray of the cone, but spans one of the cone cut by
the nonnegative orthant. The flux cone of the network with stoichiometry `[1, -1, -1]`, the first
two reactions irreversible, has the elementary mode `(1, 0, 1)`; the vectors `(1, 1, 0)` and
`(1, 0, 1)` conform to `(2, 1, 1)` and sum to it, while `(0, 1, -1)` does not conform to it.
-/

namespace DomainsTest.Biology.Dynamics.ConformalElementaryVectors

open Domains.Biology.Dynamics.ConformalElementaryVectors
open WantedExt.Biology.ElementaryModesWanted
open scoped Matrix

/-- The planar cone `3 x₀ + x₁ ≥ 0, -x₀ + x₁ ≥ 0`. -/
private def A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; -1, 1]

private theorem axis_mem : (![0, 1] : Fin 2 → ℝ) ∈ polyhedralCone A := by
  intro j
  fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A vector conforming to `![0, 1]` vanishes at `0`. -/
private theorem zero_of_conforms {y : Fin 2 → ℝ} (h : Conforms y ![0, 1]) : y 0 = 0 := by
  by_contra h0
  have := h 0 h0
  simp only [Matrix.cons_val_zero, sign_zero] at this
  exact h0 (sign_eq_zero_iff.mp this)

/-- A vector conforming to `![0, 1]` is nonnegative at `1`. -/
private theorem nonneg_of_conforms {y : Fin 2 → ℝ} (h : Conforms y ![0, 1]) : 0 ≤ y 1 := by
  by_contra h0
  rw [not_le] at h0
  have := h 1 h0.ne
  simp [sign_neg h0] at this

/-- The vector `(0, 1)`, spanning the positive `x₁`-axis, is conformally non-decomposable in the
cone. -/
theorem axis_isConformallyNonDecomposable :
    IsConformallyNonDecomposable (polyhedralCone A) ![0, 1] := by
  refine ⟨axis_mem, fun h => by simpa using congrFun h 1,
    fun x₁ _ x₂ _ h₁ h₂ hc₁ hc₂ _ => ?_⟩
  have a₁ := zero_of_conforms hc₁
  have a₂ := zero_of_conforms hc₂
  have b₁ : x₁ 1 ≠ 0 := fun h => h₁ (funext fun i => by fin_cases i <;> simp [a₁, h])
  have b₂ : x₂ 1 ≠ 0 := fun h => h₂ (funext fun i => by fin_cases i <;> simp [a₂, h])
  have p₁ := lt_of_le_of_ne (nonneg_of_conforms hc₁) (Ne.symm b₁)
  have p₂ := lt_of_le_of_ne (nonneg_of_conforms hc₂) (Ne.symm b₂)
  refine ⟨x₁ 1 / x₂ 1, div_pos p₁ p₂, funext fun i => ?_⟩
  fin_cases i
  · simp [a₁, a₂]
  · simp [div_mul_cancel₀ _ b₂]

/-- The vector `(0, 1)` does not span an extreme ray of the cone. -/
theorem axis_not_isExtremeRay : ¬ IsExtremeRay (polyhedralCone A) ![0, 1] := by
  -- `(0, 1)` is the sum of `(1/4, 1/4)` and `(-1/4, 3/4)`, both in the cone and off the axis.
  rintro ⟨-, -, hface⟩
  have hu : (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ polyhedralCone A := by
    intro j
    fin_cases j <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv : (![-1 / 4, 3 / 4] : Fin 2 → ℝ) ∈ polyhedralCone A := by
    intro j
    fin_cases j <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsum : (1 : ℝ) • (![1 / 4, 1 / 4] : Fin 2 → ℝ) + ![-1 / 4, 3 / 4] ∈
      PointedCone.hull ℝ {(![0, 1] : Fin 2 → ℝ)} := by
    refine PointedCone.mem_hull_singleton.mpr ⟨1, zero_le_one, funext fun i => ?_⟩
    fin_cases i <;> norm_num
  obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.mp
    (hface.mem_of_smul_add_mem hu hv one_pos hsum)
  have := congrFun hr 0
  norm_num at this

/-- The vector `(0, 1)` spans an extreme ray of the cone cut by the nonnegative orthant. -/
theorem axis_isExtremeRay_orthant :
    IsExtremeRay (polyhedralCone A ⊓ orthant fun _ => 1) ![0, 1] := by
  have hσ : (![0, 1] : Fin 2 → ℝ) ∈ orthant fun _ => 1 := by
    intro i hi
    fin_cases i
    · simp at hi
    · simp
  exact (isConformallyNonDecomposable_iff_isExtremeRay hσ).mp axis_isConformallyNonDecomposable

/-- The stoichiometry `[1, -1, -1]` of three reactions on one metabolite. -/
private def N : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, -1]

/-- The first two reactions are irreversible. -/
private def irrev : Set (Fin 3) := {0, 1}

private theorem mem_fluxCone {v : Fin 3 → ℝ} (h : v 0 = v 1 + v 2) (h0 : 0 ≤ v 0)
    (h1 : 0 ≤ v 1) : v ∈ fluxCone N irrev := by
  refine ⟨funext fun k => ?_, fun i hi => ?_⟩
  · fin_cases k
    simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h]
  · rcases hi with rfl | rfl
    · exact h0
    · exact h1

/-- `(1, 0, 1)` is an elementary mode of the flux cone. -/
theorem isElementaryMode_one_zero_one : IsElementaryMode (fluxCone N irrev) ![1, 0, 1] := by
  refine ⟨mem_fluxCone (by norm_num) (by norm_num) (by norm_num),
    fun h => by simpa using congrFun h 0, fun w hw hw0 hss => ?_⟩
  have hk : w 0 - w 1 - w 2 = 0 := by
    have := congrFun hw.1 0
    simpa [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using this
  have h1 : w 1 = 0 := by
    by_contra h
    simpa using hss.le h
  obtain ⟨i, hi, hiw⟩ := Set.exists_of_ssubset hss
  simp only [Function.mem_support, not_not] at hiw
  apply hw0
  fin_cases i
  · funext k
    fin_cases k <;> simp_all
  · simp at hi
  · funext k
    fin_cases k <;> simp_all

/-- The elementary mode `(1, 0, 1)` is conformally non-decomposable in the flux cone. -/
theorem isConformallyNonDecomposable_one_zero_one :
    IsConformallyNonDecomposable (fluxCone N irrev) ![1, 0, 1] := by
  rw [fluxCone_eq_sCone]
  exact (isElementaryMode_iff _ _ _).2.mp (by
    rw [← fluxCone_eq_sCone]
    exact isElementaryMode_one_zero_one)

/-- The vectors `(1, 1, 0)` and `(1, 0, 1)` conform to `(2, 1, 1)` and sum to it. -/
theorem conformal_sum_example :
    Conforms ![1, 1, 0] ![2, 1, 1] ∧ Conforms ![1, 0, 1] ![2, 1, 1] ∧
      (![1, 1, 0] : Fin 3 → ℝ) + ![1, 0, 1] = ![2, 1, 1] := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · fin_cases i <;> simp_all [sign_pos]
  · fin_cases i <;> simp_all [sign_pos]
  · funext i
    fin_cases i <;> norm_num

/-- The vector `(0, 1, -1)` does not conform to `(2, 1, 1)`. -/
theorem not_conforms_example : ¬ Conforms ![0, 1, -1] ![2, 1, 1] := by
  -- In `(2, 1, 1) = (2, 0, 2) + (0, 1, -1)` the reversible third reaction would run backwards.
  intro h
  have := h 2 (by norm_num)
  simp [sign_neg, sign_pos] at this

/-- Every nonzero steady-state flux of this network is a conformal sum of at most three of its
elementary modes. -/
theorem exists_conformal_sum_fluxCone {v : Fin 3 → ℝ} (hv : v ∈ fluxCone N irrev)
    (hv0 : v ≠ 0) : ∃ E : Finset (Fin 3 → ℝ),
      (∀ e ∈ E, IsElementaryMode (fluxCone N irrev) e ∧ Conforms e v) ∧ E.card ≤ 3 ∧
        ∑ e ∈ E, e = v := by
  rw [fluxCone_eq_sCone] at hv ⊢
  obtain ⟨E, hE, -, -, hcard, hsum⟩ := exists_conformal_sum_of_mem_sCone _ _ hv hv0
  exact ⟨E, hE, hcard.trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans
    (by simp [Set.ncard_univ])), hsum⟩

end DomainsTest.Biology.Dynamics.ConformalElementaryVectors
