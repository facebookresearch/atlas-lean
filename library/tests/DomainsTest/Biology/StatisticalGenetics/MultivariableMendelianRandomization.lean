/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MultivariableMendelianRandomization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Multivariable Mendelian randomization examples

Tests cover two exposures with four valid instruments and one invalid instrument, scalar
pleiotropic and outcome ratios, a tied competing group, and the valid-instrument lower bound.

Source: Zhaotong Lin, Haoran Xue, Wei Pan, "Robust multivariable Mendelian randomization
based on constrained maximum likelihood", The American Journal of Human Genetics (2023),
https://doi.org/10.1016/j.ajhg.2023.02.014.
-/

public section

namespace DomainsTest.Biology.MultivariableMendelianRandomization

open WantedExt.Biology.MultivariableMendelianRandomizationWanted
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

private def multiX : Matrix (Fin 5) (Fin 2) ℝ :=
  ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1]]

private def multiR : Fin 5 → ℝ := ![0, 0, 0, 0, 1]

private def multiTheta : Fin 2 → ℝ := ![2, 3]

private def multiY : Fin 5 → ℝ := ![2, 2, 3, 3, 6]

private theorem multi_model : Fits multiX multiY multiTheta multiR := by
  intro i
  fin_cases i <;> norm_num [Fits, multiX, multiY, multiTheta, multiR,
    dotProduct, Fin.sum_univ_two]

private theorem multi_nonzero : ∀ i, multiX i ≠ 0 := by
  intro i h
  have hsum := congrArg (fun v : Fin 2 → ℝ => v 0 + v 1) h
  fin_cases i <;> norm_num [multiX] at hsum

private theorem multi_plurality : Plurality multiX multiR := by
  classical
  have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  have hv : (validInstruments multiR).card = 4 := by
    norm_num [validInstruments, hu, multiR, Finset.filter_insert, Finset.filter_singleton]
  refine ⟨?_, ?_⟩
  · let A := multiX.submatrix (fun i : {i : Fin 5 // multiR i = 0} => i.val) id
    have hinj : Function.Injective A.mulVecLin := by
      intro c d h
      have h0 := congrFun h (⟨0, by norm_num [multiR]⟩ : {i : Fin 5 // multiR i = 0})
      have h1 := congrFun h (⟨2, by norm_num [multiR]⟩ : {i : Fin 5 // multiR i = 0})
      funext j
      fin_cases j
      · simpa [A, Matrix.submatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, multiX]
          using h0
      · simpa [A, Matrix.submatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, multiX]
          using h1
    rw [← Matrix.finrank_range_mulVecLin]
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) = 2
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · intro c hc
    rw [hv]
    have hsome : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h
      apply hc
      push Not at h
      funext j
      fin_cases j <;> simp [h]
    rcases hsome with h0 | h1
    · have hs : (Finset.univ.filter fun i => multiR i = dotProduct (multiX i) c) ⊆
          {2, 3, 4} := by
        intro i hi
        fin_cases i <;> simp_all [multiR, multiX, dotProduct, Fin.sum_univ_two]
      have hb := Finset.card_le_card hs
      norm_num at hb
      simpa only [dotProduct, Fin.sum_univ_two] using
        lt_of_le_of_lt hb (by decide : 3 < 4)
    · have hs : (Finset.univ.filter fun i => multiR i = dotProduct (multiX i) c) ⊆
          {0, 1, 4} := by
        intro i hi
        fin_cases i <;> simp_all [multiR, multiX, dotProduct, Fin.sum_univ_two]
      have hb := Finset.card_le_card hs
      norm_num at hb
      simpa only [dotProduct, Fin.sum_univ_two] using
        lt_of_le_of_lt hb (by decide : 3 < 4)

private theorem multivariable_identified :
    Identifiable multiX multiY multiTheta multiR ∧
      2 ≤ (validInstruments multiR).card := by
  have h := identifiable_iff_plurality 5 2 multiX multiY multiTheta multiR
    multi_nonzero multi_model
  exact ⟨h.1.mpr multi_plurality, h.2.1 multi_plurality⟩

private def scalarX : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![2], ![1]]

private def scalarR : Fin 3 → ℝ := ![0, 0, 1]

private def scalarTheta : Fin 1 → ℝ := ![2]

private def scalarY : Fin 3 → ℝ := ![2, 4, 3]

private theorem scalar_model : Fits scalarX scalarY scalarTheta scalarR := by
  intro i
  fin_cases i <;> norm_num [scalarX, scalarY, scalarTheta, scalarR,
    dotProduct, Fin.sum_univ_one]

private theorem scalar_nonzero : ∀ i, scalarX i ≠ 0 := by
  intro i h
  have h0 := congrFun h 0
  fin_cases i <;> norm_num [scalarX] at h0

private theorem scalar_ratios : ∀ c : ℝ, c ≠ 0 →
    (Finset.univ.filter fun i => ratioEstimate (fun j => scalarX j 0) scalarR i = c).card <
      (validInstruments scalarR).card := by
  classical
  intro c hc
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hv : (validInstruments scalarR).card = 2 := by
    norm_num [validInstruments, scalarR, hu, Finset.filter_insert, Finset.filter_singleton]
  have hs : (Finset.univ.filter fun i =>
      ratioEstimate (fun j => scalarX j 0) scalarR i = c) ⊆ {2} := by
    intro i hi
    fin_cases i <;> simp_all [scalarX, scalarR, ratioEstimate]
  have hb := Finset.card_le_card hs
  norm_num at hb
  rw [hv]
  omega

private theorem scalar_identified_and_outcome_ratios :
    Identifiable scalarX scalarY scalarTheta scalarR ∧
      ∀ a : ℝ, a ≠ scalarTheta 0 →
        (Finset.univ.filter fun i => scalarR i ≠ 0 ∧
          ratioEstimate (fun j => scalarX j 0) scalarY i = a).card <
            (validInstruments scalarR).card := by
  have h := identifiable_iff_plurality 3 1 scalarX scalarY scalarTheta scalarR
    scalar_nonzero scalar_model
  have hp := (h.2.2 rfl 0).1.mpr scalar_ratios
  exact ⟨h.1.mpr hp, (h.2.2 rfl 0).2.mp hp⟩

private theorem tied_group_not_identified :
    ¬ Identifiable (![![1], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)
      ![2, 3] ![2] ![0, 1] := by
  classical
  let bX : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![1]]
  have hx : ∀ i, bX i ≠ 0 := by
    intro i hi
    have h0 := congrFun hi 0
    fin_cases i <;> norm_num [bX] at h0
  have hm : Fits bX ![2, 3] ![2] ![0, 1] := by
    intro i
    fin_cases i <;> norm_num [bX, dotProduct, Fin.sum_univ_one]
  have h := identifiable_iff_plurality 2 1 bX ![2, 3] ![2] ![0, 1] hx hm
  intro hi
  have hp := (h.2.2 rfl 0).1.mp (h.1.mp hi) 1 one_ne_zero
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  norm_num [bX, ratioEstimate, validInstruments, hu,
    Finset.filter_insert, Finset.filter_singleton] at hp

/-- Too few valid instruments rules out identification, by the exposure-count bound. -/
private theorem insufficient_valid_instruments {m L : ℕ}
    (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) (hX : ∀ i, bX i ≠ 0)
    (hmodel : Fits bX bY θ r) (hfew : (validInstruments r).card < L) :
    ¬ Identifiable bX bY θ r := by
  have h := identifiable_iff_plurality m L bX bY θ r hX hmodel
  intro hi
  exact (Nat.not_lt_of_ge (h.2.1 (h.1.mp hi))) hfew

private theorem rank_deficiency_not_identified {m L : ℕ}
    (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) (hX : ∀ i, bX i ≠ 0)
    (hmodel : Fits bX bY θ r)
    (hrank : (bX.submatrix (fun i : {i : Fin m // r i = 0} => i.val) id).rank ≠ L) :
    ¬ Identifiable bX bY θ r := by
  have h := identifiable_iff_plurality m L bX bY θ r hX hmodel
  intro hi
  exact hrank (h.1.mp hi).1

end DomainsTest.Biology.MultivariableMendelianRandomization
