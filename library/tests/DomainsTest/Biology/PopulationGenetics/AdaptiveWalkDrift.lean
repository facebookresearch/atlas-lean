/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.AdaptiveWalkDrift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for adaptation time on unimodal and ridge landscapes

* With `N = 3` and `β = 1/2`, a neutral mutation fixes with probability `1/3`, and
  `p_fix(-1) = e^{-2} p_fix(1)`.
* The ridge landscape on two sites takes the values `0, 0, 1, 2` on the genotypes `00, 01, 10,
  11`; the ridge landscape is unimodal for every `n`; and its weak-mutation chain on two sites
  with `N = 3` and `β = 1/2` is stochastic.
* With `n = 2`, `N = 3` and `β = 1/2`, the drift on the ridge landscape at every genotype with a
  zero is at least `(1 - 3e^{-2}) p_fix(1) / 2`, and the expected time to the peak from every
  genotype is at most `4 / ((1 - 3e^{-2}) p_fix(1))`.
-/

open Domains.Biology.PopulationGenetics.AdaptiveWalkDrift Matrix Real

namespace DomainsTest.Biology.PopulationGenetics.AdaptiveWalkDrift

/-- With `N = 3` and `β = 1/2`, a neutral mutation fixes with probability `1/3`. -/
example : pFix 3 (1 / 2) 0 = 1 / 3 := by
  norm_num [pFix, MathlibExt.Biology.PopulationGenetics.Diffusion.kimuraFixation]

/-- With `N = 3` and `β = 1/2`, `p_fix(-1) = e^{-2} p_fix(1)`. -/
example : pFix 3 (1 / 2) (-1) = exp (-2) * pFix 3 (1 / 2) 1 := by
  rw [pFix_neg (by norm_num)]
  norm_num

/-- The ridge landscape on two sites takes the values `0, 0, 1, 2` on `00, 01, 10, 11`. -/
example : ridge ![false, false] = 0 ∧ ridge ![false, true] = 0 ∧ ridge ![true, false] = 1 ∧
    ridge ![true, true] = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ridge_eq_of_eq_false (x := ![false, false]) (k := 0) rfl (fun j hj => by simp at hj)
  · simpa using ridge_eq_of_eq_false (x := ![false, true]) (k := 0) rfl (fun j hj => by simp at hj)
  · simpa using ridge_eq_of_eq_false (x := ![true, false]) (k := 1) rfl (fun j hj => by
      fin_cases j <;> simp_all)
  · simpa using ridge_of_forall (x := ![true, true]) (fun j => by fin_cases j <;> rfl)

/-- The ridge landscape is unimodal: off the all-ones genotype, flipping the first zero raises
fitness. -/
example (n : ℕ) : IsUnimodal (ridge (n := n)) := by
  intro x hx
  have hz : ∃ j, x j = false := by
    by_contra h
    simp only [not_exists, Bool.not_eq_false] at h
    obtain ⟨y, hy⟩ := hx
    linarith [ridge_of_forall h, ridge_le y]
  obtain ⟨j, hj⟩ := hz
  obtain ⟨k, hk, hmin⟩ :=
    (Finset.univ.filter fun i => x i = false).exists_min_image id ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hk hmin
  have hlt : ∀ i < k, x i = true := fun i hi => by
    by_contra hne
    exact absurd hi (not_lt.2 (hmin i (by simpa using hne)))
  refine ⟨k, ?_⟩
  rw [ridge_eq_of_eq_false hk hlt]
  linarith [le_ridge_flip_self hk hlt]

/-- The weak-mutation chain of the ridge landscape on two sites, with `N = 3` and `β = 1/2`, is
stochastic. -/
example : weakMutationMatrix 3 (1 / 2) (ridge (n := 2)) ∈ rowStochastic ℝ (Fin 2 → Bool) :=
  weakMutationMatrix_mem_rowStochastic (by norm_num) _ _

/-- With `n = 2`, `N = 3` and `β = 1/2`, at every genotype with a zero (the three genotypes off
the peak) the drift is at least `(1 - 3e^{-2}) p_fix(1) / 2`. -/
example (x : Fin 2 → Bool) (hx : ∃ j, x j = false) :
    (1 - 3 * exp (-2)) * pFix 3 (1 / 2) 1 / 2 ≤ drift 3 (1 / 2) ridge x := by
  have h := drift_ridge_ge_const (n := 2) (N := 3) (β := 1 / 2) (by norm_num) le_rfl hx
  simpa using h

/-- With `n = 2`, `N = 3` and `β = 1/2`, the expected time to the peak from every genotype is at
most `4 / ((1 - 3e^{-2}) p_fix(1))`. -/
example (x : Fin 2 → Bool) :
    expectedHittingTime (weakMutationMatrix 3 (1 / 2) ridge) {y | ∀ j, y j = true} x ≤
      ENNReal.ofReal (4 / ((1 - 3 * exp (-2)) * pFix 3 (1 / 2) 1)) := by
  have h := expectedHittingTime_ridge_le (n := 2) (N := 3) (β := 1 / 2) (by norm_num) le_rfl x
  norm_num at h ⊢
  exact h

/-- The constant `1 - 3e^{-2}` lies below the `6/8` of the source. -/
example : 1 - 3 * exp (-2) < 6 / 8 := by
  linarith [one_sub_three_mul_exp_neg_two_mem.2]

end DomainsTest.Biology.PopulationGenetics.AdaptiveWalkDrift
