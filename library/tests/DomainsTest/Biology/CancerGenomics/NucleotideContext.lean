/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NucleotideContext
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the nucleotide-context null model.

A gene with two candidate mutations with mutabilities `λ = (1, 3)` (total `Λ = 4`):

* a single passenger mutation hits them with probabilities `1/4` and `3/4`;
* two passenger mutations give the placements `(2, 0)`, `(1, 1)`, `(0, 2)` the positional
  probabilities `1/16`, `3/8 = 6/16`, `9/16`, and a count vector with another total has
  positional probability `0`;
* adding a mutation at the less mutable candidate gives the less probable configuration, with
  the ratio of mutabilities `1 : 3`;
* the proportional mutabilities `(2, 6)` give the same positional term, while flat mutabilities
  `(5, 5)` give `(1, 1)` the probability `1/2`;
* with the regional law concentrated at `2` mutations, the joint null law of `(1, 1)` is `3/8`;
  `(2, 0)` is more extreme than `(1, 1)`, while `(0, 2)`, `(1, 1)` itself and `(1, 0)` (fewer
  mutations, though of null probability `0`) are not, and `(3, 0)` (more mutations, null
  probability `0`) is; among the scenarios `(2, 0)`, `(1, 0)`, `(0, 2)` one third is extreme.

For the composite likelihood: two substitution types with `3` and `1` mutations, two window
offsets and two nucleotides of reference frequency `1/2` each; around type `0` the counts of the
two nucleotides are `2` and `1` at both offsets. Then `λ_0 = 3/2`, `λ_1 = 1/2`, the flanking
ratios are `4/3` and `2/3`, and the context `(0, 1)` of type `0` has composite likelihood
`3/2 · 4/3 · 2/3 = 4/3`. -/

@[expose] public section

open Finset ProbabilityTheory Domains.Biology.CancerGenomics.NucleotideContext

namespace DomainsTest.Biology.CancerGenomics.NucleotideContext

/-- Mutabilities `(1, 3)` of a gene with two candidate mutations (non-vacuity witness of
`Mutability`). -/
noncomputable def twoSite : Mutability (Fin 2) :=
  ⟨![1, 3], by intro i; fin_cases i <;> norm_num⟩

/-- The proportional mutabilities `(2, 6)`. -/
noncomputable def twoSiteScaled : Mutability (Fin 2) :=
  ⟨![2, 6], by intro i; fin_cases i <;> norm_num⟩

/-- Flat mutabilities `(5, 5)`. -/
noncomputable def twoSiteFlat : Mutability (Fin 2) :=
  ⟨![5, 5], by intro i; fin_cases i <;> norm_num⟩

theorem total_twoSite : ∑ j, twoSite.score j = 4 := by
  simp [twoSite, Fin.sum_univ_two]; norm_num

theorem single_zero : positionalProb twoSite 1 (Pi.single 0 1) = 1 / 4 := by
  rw [positionalProb_single, total_twoSite]; simp [twoSite]

theorem single_one : positionalProb twoSite 1 (Pi.single 1 1) = 3 / 4 := by
  rw [positionalProb_single, total_twoSite]; simp [twoSite]

theorem prob_two_zero : positionalProb twoSite 2 ![2, 0] = 1 / 16 := by
  rw [positionalProb_eq twoSite (by simp [Fin.sum_univ_two]), total_twoSite]
  simp [twoSite, Fin.prod_univ_two, Nat.factorial]; norm_num

theorem prob_one_one : positionalProb twoSite 2 ![1, 1] = 3 / 8 := by
  rw [positionalProb_eq twoSite (by simp [Fin.sum_univ_two]), total_twoSite]
  simp [twoSite, Fin.prod_univ_two, Nat.factorial]; norm_num

theorem prob_zero_two : positionalProb twoSite 2 ![0, 2] = 9 / 16 := by
  rw [positionalProb_eq twoSite (by simp [Fin.sum_univ_two]), total_twoSite]
  simp [twoSite, Fin.prod_univ_two, Nat.factorial]; norm_num

theorem prob_off_simplex : positionalProb twoSite 2 ![1, 0] = 0 :=
  positionalProb_of_sum_ne twoSite (by simp [Fin.sum_univ_two])

/-- The three placements of two mutations exhaust the positional mass. -/
theorem prob_sum_three : positionalProb twoSite 2 ![2, 0] + positionalProb twoSite 2 ![1, 1] +
    positionalProb twoSite 2 ![0, 2] = 1 := by
  rw [prob_two_zero, prob_one_one, prob_zero_two]; norm_num

theorem sum_two : ∑ v ∈ piAntidiag univ 2, positionalProb twoSite 2 v = 1 :=
  sum_positionalProb twoSite 2

/-- Adding the mutation at the less mutable candidate `0` gives the less probable
configuration. -/
theorem less_mutable_less_probable :
    positionalProb twoSite 1 (0 + Pi.single 0 1) < positionalProb twoSite 1 (0 + Pi.single 1 1) :=
  positionalProb_add_single_lt twoSite (by simp) rfl (by simp [twoSite])

/-- The ratio identity with `u = 0`: `1 · 3 · P(e₀) = 1 · 1 · P(e₁)`. -/
theorem ratio_identity :
    ((0 : ℝ) + 1) * twoSite.score 1 * positionalProb twoSite 1 (0 + Pi.single 0 1) =
      ((0 : ℝ) + 1) * twoSite.score 0 * positionalProb twoSite 1 (0 + Pi.single 1 1) := by
  simpa using mul_positionalProb_add_single twoSite (u := 0) (by simp) 0 1

theorem scaled_same : positionalProb twoSiteScaled 2 ![1, 1] = 3 / 8 := by
  rw [positionalProb_eq_of_proportional twoSite twoSiteScaled (c := 2) (by norm_num)
    (fun i => by fin_cases i <;> norm_num [twoSite, twoSiteScaled]), prob_one_one]

theorem flat_one_one : positionalProb twoSiteFlat 2 ![1, 1] = 1 / 2 := by
  rw [positionalProb_of_score_eq twoSiteFlat (c := 5) (by norm_num)
    (fun i => by fin_cases i <;> simp [twoSiteFlat]) (by simp [Fin.sum_univ_two])]
  simp [Fin.prod_univ_two, Nat.factorial]; norm_num

theorem nullLaw_pure_one_one :
    nullLaw (PMF.pure 2) twoSite ![1, 1] = ENNReal.ofReal (3 / 8) := by
  rw [nullLaw_apply]
  have h : ∑ i, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_two]
  rw [h, prob_one_one, PMF.pure_apply, ite_eq_left rfl, one_mul]

theorem nullLaw_pure_two_zero :
    nullLaw (PMF.pure 2) twoSite ![2, 0] = ENNReal.ofReal (1 / 16) := by
  rw [nullLaw_apply]
  have h : ∑ i, (![2, 0] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_two]
  rw [h, prob_two_zero, PMF.pure_apply, ite_eq_left rfl, one_mul]

theorem nullLaw_pure_zero_two :
    nullLaw (PMF.pure 2) twoSite ![0, 2] = ENNReal.ofReal (9 / 16) := by
  rw [nullLaw_apply]
  have h : ∑ i, (![0, 2] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_two]
  rw [h, prob_zero_two, PMF.pure_apply, ite_eq_left rfl, one_mul]

theorem nullLaw_pure_of_ne {v : Fin 2 → ℕ} (hv : ∑ i, v i ≠ 2) :
    nullLaw (PMF.pure 2) twoSite v = 0 := by
  rw [nullLaw_apply, PMF.pure_apply, ite_eq_right hv, zero_mul]

theorem nullLaw_toReal_one_one : (nullLaw (PMF.pure 2) twoSite ![1, 1]).toReal = 3 / 8 := by
  rw [nullLaw_pure_one_one, ENNReal.toReal_ofReal (by norm_num)]

theorem total_law : (nullLaw (PMF.pure 2) twoSite).map (fun v => ∑ i, v i) = PMF.pure 2 :=
  map_sum_nullLaw _ _

theorem two_zero_extreme : ![2, 0] ∈ extremeSet (PMF.pure 2) twoSite ![1, 1] := by
  refine ⟨by simp [Fin.sum_univ_two], ?_⟩
  rw [nullLaw_pure_two_zero, nullLaw_pure_one_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

theorem zero_two_not_extreme : ![0, 2] ∉ extremeSet (PMF.pure 2) twoSite ![1, 1] := by
  rintro ⟨-, h⟩
  rw [nullLaw_pure_zero_two, nullLaw_pure_one_one] at h
  have := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 h
  norm_num at this

theorem self_not_extreme : ![1, 1] ∉ extremeSet (PMF.pure 2) twoSite ![1, 1] :=
  fun h => lt_irrefl _ h.2

/-- `(1, 0)` has null probability `0 < 3/8` but fewer mutations: it is not extreme. -/
theorem fewer_not_extreme : ![1, 0] ∉ extremeSet (PMF.pure 2) twoSite ![1, 1] := by
  rintro ⟨h, -⟩
  simp [Fin.sum_univ_two] at h

/-- `(3, 0)` has more mutations and null probability `0 < 3/8`: it is extreme. -/
theorem more_extreme : ![3, 0] ∈ extremeSet (PMF.pure 2) twoSite ![1, 1] := by
  refine ⟨by simp [Fin.sum_univ_two], ?_⟩
  rw [nullLaw_pure_of_ne (by simp [Fin.sum_univ_two]), nullLaw_pure_one_one]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-- Scenarios `(2, 0)`, `(1, 0)`, then `(0, 2)` from index 2 on. -/
def sims : ℕ → Fin 2 → ℕ := fun j => if j = 0 then ![2, 0] else if j = 1 then ![1, 0] else ![0, 2]

theorem fraction_three : scenarioFraction (PMF.pure 2) twoSite ![1, 1] sims 3 = 1 / 3 := by
  rw [scenarioFraction, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : sims 0 = ![2, 0] := rfl
  have h1 : sims 1 = ![1, 0] := rfl
  have h2 : sims 2 = ![0, 2] := rfl
  rw [h0, h1, h2]
  rw [Set.indicator_of_mem two_zero_extreme, Set.indicator_of_notMem fewer_not_extreme,
    Set.indicator_of_notMem zero_two_not_extreme]
  norm_num

theorem fraction_zero : scenarioFraction (PMF.pure 2) twoSite ![1, 1] sims 0 = 0 := by
  simp [scenarioFraction]

/-! ### Composite likelihood -/

/-- Mutation counts `3` and `1` of two substitution types. -/
def vtype : Fin 2 → ℕ := ![3, 1]

/-- Counts of the two nucleotides around each type at each of two offsets. -/
def vseq : Fin 2 → Fin 2 → Fin 2 → ℕ := fun t _ => if t = 0 then ![2, 1] else ![1, 0]

/-- Reference nucleotides of the two types. -/
def ref : Fin 2 → Fin 2 := fun t => t

/-- Uniform reference frequencies `1/2`. -/
noncomputable def fref : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1 / 2

theorem typeLikelihood_zero : typeLikelihood vtype 0 = 3 / 2 := by
  simp [typeLikelihood, vtype, Fin.sum_univ_two]; norm_num

theorem typeLikelihood_one : typeLikelihood vtype 1 = 1 / 2 := by
  simp [typeLikelihood, vtype, Fin.sum_univ_two]; norm_num

theorem sum_type : ∑ t, typeLikelihood vtype t = 2 := by
  rw [sum_typeLikelihood vtype (by simp [vtype, Fin.sum_univ_two])]; simp

theorem flank_zero_zero (p : Fin 2) : flankLikelihood vtype vseq ref fref 0 p 0 = 4 / 3 := by
  simp [flankLikelihood, vtype, vseq, fref]; norm_num

theorem flank_zero_one (p : Fin 2) : flankLikelihood vtype vseq ref fref 0 p 1 = 2 / 3 := by
  simp [flankLikelihood, vtype, vseq, fref]; norm_num

theorem flank_mean_one (p : Fin 2) :
    ∑ n, fref (ref 0) p n * flankLikelihood vtype vseq ref fref 0 p n = 1 :=
  sum_mul_flankLikelihood vtype vseq ref fref (by simp [vtype]) (fun _ => by norm_num [fref])
    (by simp [vseq, vtype, Fin.sum_univ_two])

theorem composite_zero_one :
    compositeLikelihood vtype vseq ref fref 0 ![0, 1] = 4 / 3 := by
  rw [compositeLikelihood, Fin.prod_univ_two, typeLikelihood_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [flank_zero_zero, flank_zero_one]
  norm_num

/-- Changing the second flanking nucleotide from `1` to `0` multiplies by `(4/3) / (2/3) = 2`. -/
theorem composite_update :
    compositeLikelihood vtype vseq ref fref 0 (Function.update ![0, 1] 1 0) = 8 / 3 := by
  have h := compositeLikelihood_update vtype vseq ref fref 0 ![0, 1] 1 0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  rw [composite_zero_one, flank_zero_zero, flank_zero_one] at h
  linarith

theorem composite_pos : 0 < compositeLikelihood vtype vseq ref fref 0 ![0, 1] :=
  compositeLikelihood_pos vtype vseq ref fref (by simp [vtype])
    (fun p => by fin_cases p <;> simp [vseq]) (fun _ => by norm_num [fref])

/-- Flat flanking counts `vseq' = (3/2, 3/2)`, impossible in `ℕ`, are replaced by a type with
`2` mutations and flanking counts `(1, 1)`: then every context has `λ_pos = λ_t`. -/
theorem composite_flat :
    compositeLikelihood (![2, 2] : Fin 2 → ℕ) (fun _ _ _ => 1) ref fref 0 ![0, 1] =
      typeLikelihood (![2, 2] : Fin 2 → ℕ) 0 :=
  compositeLikelihood_of_flat _ _ ref fref (by simp) (fun _ _ => by norm_num [fref])
    (fun _ _ => by simp [fref]) _

end DomainsTest.Biology.CancerGenomics.NucleotideContext
