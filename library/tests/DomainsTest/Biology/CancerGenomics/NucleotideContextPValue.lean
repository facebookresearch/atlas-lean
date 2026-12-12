/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NucleotideContextPValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the nucleotide-context `p`-value.

A gene with two candidate mutations with mutabilities `λ = (1, 3)` and a regional law
concentrated at `2` mutations. The placements `(2, 0)`, `(1, 1)`, `(0, 2)` of the two mutations
have null probabilities `1/16`, `3/8 = 6/16`, `9/16`, so:

* the observed `(1, 1)` has `p`-value `1/16` (only `(2, 0)` is strictly less probable);
* the least probable `(2, 0)` has `p`-value `0` (ties and the observation itself do not count);
* the most probable `(0, 2)` has `p`-value `1/16 + 6/16 = 7/16`, and `p + P(v₀) = 1` there, so
  the bound `p(v₀) + P(v₀) ≤ 1` is attained;
* the regional tail `P(N ≥ 2)` is `1`, and the factorization through the conditional law then
  gives the conditional context probability `1/16` for `(1, 1)`. -/

@[expose] public section

open Finset ProbabilityTheory Domains.Biology.CancerGenomics.NucleotideContext
  Domains.Biology.CancerGenomics.NucleotideContextPValue

namespace DomainsTest.Biology.CancerGenomics.NucleotideContextPValue

/-- Mutabilities `(1, 3)` of a gene with two candidate mutations. -/
noncomputable def twoSite : Mutability (Fin 2) :=
  ⟨![1, 3], by intro i; fin_cases i <;> norm_num⟩

theorem total_twoSite : ∑ j, twoSite.score j = 4 := by
  simp [twoSite, Fin.sum_univ_two]; norm_num

theorem prob_two_zero : positionalProb twoSite 2 ![2, 0] = 1 / 16 := by
  rw [positionalProb_eq twoSite (by simp [Fin.sum_univ_two]), total_twoSite]
  simp [twoSite, Fin.prod_univ_two, Nat.factorial]; norm_num

theorem prob_one_one : positionalProb twoSite 2 ![1, 1] = 3 / 8 := by
  rw [positionalProb_eq twoSite (by simp [Fin.sum_univ_two]), total_twoSite]
  simp [twoSite, Fin.prod_univ_two, Nat.factorial]; norm_num

theorem prob_zero_two : positionalProb twoSite 2 ![0, 2] = 9 / 16 := by
  rw [positionalProb_eq twoSite (by simp [Fin.sum_univ_two]), total_twoSite]
  simp [twoSite, Fin.prod_univ_two, Nat.factorial]; norm_num

/-- The count vectors of two candidate mutations with total `2`. -/
theorem antidiag_two :
    piAntidiag (univ : Finset (Fin 2)) 2 = {![2, 0], ![1, 1], ![0, 2]} := by
  ext v
  simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Fin.sum_univ_two, mem_insert,
    mem_singleton, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> omega

theorem pValue_one_one : contextPValue (PMF.pure 2) twoSite ![1, 1] = 1 / 16 := by
  rw [contextPValue_pure twoSite (by simp [Fin.sum_univ_two]), antidiag_two,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [prob_two_zero, prob_one_one, prob_zero_two]
  norm_num
  exact prob_two_zero

theorem pValue_two_zero : contextPValue (PMF.pure 2) twoSite ![2, 0] = 0 := by
  rw [contextPValue_pure twoSite (by simp [Fin.sum_univ_two]), antidiag_two,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [prob_two_zero, prob_one_one, prob_zero_two]
  norm_num

theorem pValue_zero_two : contextPValue (PMF.pure 2) twoSite ![0, 2] = 7 / 16 := by
  rw [contextPValue_pure twoSite (by simp [Fin.sum_univ_two]), antidiag_two,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [prob_two_zero, prob_one_one, prob_zero_two]
  norm_num
  rw [prob_two_zero, prob_one_one]
  norm_num

theorem nullLaw_zero_two : (nullLaw (PMF.pure 2) twoSite ![0, 2]).toReal = 9 / 16 := by
  have h : ∑ i, (![0, 2] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_two]
  rw [nullLaw_toReal, h, prob_zero_two, PMF.pure_apply, ite_eq_left rfl]
  simp

/-- The bound `p(v₀) + P(v₀) ≤ 1` is attained at the most probable placement. -/
theorem bound_attained :
    contextPValue (PMF.pure 2) twoSite ![0, 2] + (nullLaw (PMF.pure 2) twoSite ![0, 2]).toReal =
      1 := by
  rw [pValue_zero_two, nullLaw_zero_two]; norm_num

theorem bound_one_one :
    contextPValue (PMF.pure 2) twoSite ![1, 1] + (nullLaw (PMF.pure 2) twoSite ![1, 1]).toReal ≤
      1 :=
  contextPValue_add_nullLaw_le_one _ _ _

/-- A less probable placement with the same total is at least as significant. -/
theorem le_one_one_zero_two :
    contextPValue (PMF.pure 2) twoSite ![1, 1] ≤ contextPValue (PMF.pure 2) twoSite ![0, 2] := by
  rw [pValue_one_one, pValue_zero_two]; norm_num

theorem tail_one :
    ((PMF.pure 2 : PMF ℕ).toOuterMeasure {n | ∑ i, (![1, 1] : Fin 2 → ℕ) i ≤ n}).toReal = 1 := by
  rw [PMF.toOuterMeasure_pure_apply]
  simp [Fin.sum_univ_two]

theorem pValue_le_tail :
    contextPValue (PMF.pure 2) twoSite ![1, 1] ≤
      ((PMF.pure 2 : PMF ℕ).toOuterMeasure {n | ∑ i, (![1, 1] : Fin 2 → ℕ) i ≤ n}).toReal :=
  contextPValue_le_tail _ _ _

/-- With tail `1`, the conditional context probability of `(1, 1)` is its `p`-value `1/16`. -/
theorem cond_one_one :
    ((nullLaw (PMF.pure 2) twoSite).toMeasure[{v | nullLaw (PMF.pure 2) twoSite v <
        nullLaw (PMF.pure 2) twoSite ![1, 1]} |
        {v | ∑ i, (![1, 1] : Fin 2 → ℕ) i ≤ ∑ i, v i}]).toReal =
      1 / 16 := by
  have h := contextPValue_eq_tail_mul_cond (PMF.pure 2) twoSite ![1, 1]
  rw [pValue_one_one, tail_one, one_mul] at h
  exact h.symm

end DomainsTest.Biology.CancerGenomics.NucleotideContextPValue
