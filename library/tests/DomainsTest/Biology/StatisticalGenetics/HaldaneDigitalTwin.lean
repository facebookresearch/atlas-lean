/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HaldaneDigitalTwin

/-!
# Digital twin randomization tests

Strict upper tails and ties give distinct finite-sample p-values.
The examples verify the upper-tail tie convention.
`DomainsTest.Biology.HaldaneDigitalTwin.rejection_bound` specializes the validity theorem
to two offspring, two chromosomes with two sites each, three twins, and mutation rate `1 / 4`.
It derives the rejection rule at level `1 / 2` for a phenotype-dependent allele statistic.

## References

S. Bates, M. Sesia, C. Sabatti, E. Candès, "Causal inference in genetic trio studies",
Proceedings of the National Academy of Sciences 117(39) (2020) 24117–24126, Eqs. 1–4,
Algorithm 1, Proposition 1, Theorem 1, and Methods ("The Haldane HMM"),
https://doi.org/10.1073/pnas.2007743117, PMCID PMC7533659.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.HaldaneDigitalTwin
open scoped BigOperators NNReal ProbabilityTheory

namespace DomainsTest.Biology.HaldaneDigitalTwin

example : digitalTwinPValue 3 3 ![0, 1, 2] = 1 / 4 := by
  simp only [digitalTwinPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

example : digitalTwinPValue 3 2 ![1, 2, 3] = 3 / 4 := by
  simp only [digitalTwinPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

example : digitalTwinPValue 3 0 ![1, 2, 3] = 1 := by
  simp only [digitalTwinPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

example : digitalTwinPValue 3 2 ![2, 2, 2] = 1 := by
  simp only [digitalTwinPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

private abbrev Site := Sites 2 (fun _ => 2)

private abbrev Alleles := Haplotypes 2 2 (fun _ => 2)

private abbrev ParentalAlleles := Parents 2 2 (fun _ => 2)

private def site : Site := ⟨0, 0⟩

private def group : Finset Site := {site}

private def score (x : Alleles) (y : ℝ) : ℝ := if x 0 true site then y else -y

private lemma measurable_score : Measurable (Function.uncurry score) := by
  have hx : Measurable fun z : Alleles × ℝ => z.1 0 true site :=
    (measurable_of_countable fun x : Alleles => x 0 true site).comp measurable_fst
  exact measurable_snd.ite (hx (measurableSet_singleton true)) measurable_snd.neg

example : outside 2 2 (fun _ => 2) group (fun _ _ _ => true) 0 true site = false := by
  simp [outside, group]

example : outside 2 2 (fun _ => 2) group (fun _ _ _ => true) 0 true ⟨1, 0⟩ = true := by
  norm_num [outside, group, site]

/-- `DomainsTest.Biology.HaldaneDigitalTwin.rejection_bound` bounds the probability that
at most one of three twins matches or exceeds the observed score, under the specified
inheritance, local null and replacement laws. -/
private theorem rejection_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ParentalAlleles) (X : Ω → Alleles) (Y : Ω → ℝ)
    (twins : Fin 3 → Ω → Alleles)
    (hA : Measurable A) (hX : Measurable X) (hY : Measurable Y)
    (htwins : ∀ k, Measurable (twins k))
    (hinheritance : ∀ (a : ParentalAlleles) (x : Alleles),
      μ {ω | A ω = a ∧ X ω = x} =
        μ {ω | A ω = a} * ENNReal.ofReal (haldaneMass 2 2 (fun _ => 2) (fun _ => 1) (1 / 4) a x))
    (hnull : ∀ (a : ParentalAlleles) (b : Alleles),
      IndepFun X Y (μ[|{ω | A ω = a ∧ outside 2 2 (fun _ => 2) group (X ω) = b}]))
    (hreplacements : ∀ (a : ParentalAlleles) (b x : Alleles)
      (z : Fin 3 → Alleles) (B : Set ℝ), MeasurableSet B →
      μ {ω | A ω = a ∧ outside 2 2 (fun _ => 2) group (X ω) = b ∧ X ω = x ∧ Y ω ∈ B ∧
        (fun k => twins k ω) = z} =
      μ {ω | A ω = a ∧ outside 2 2 (fun _ => 2) group (X ω) = b ∧ X ω = x ∧ Y ω ∈ B} *
        ∏ k, ENNReal.ofReal (conditionalMass 2 2 (fun _ => 2) (fun _ => 1) (1 / 4)
          group a b (z k))) :
    μ {ω | (Finset.univ.filter fun k => score (X ω) (Y ω) ≤ score (twins k ω) (Y ω)).card ≤ 1} ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
  classical
  have hv := isValidPValue_haldaneDigitalTwin 2 2 3 (fun _ => 2) (fun _ => 1) (1 / 4)
    (by norm_num [Set.mem_Icc]) group μ A X Y twins hA hX hY htwins hinheritance hnull
    hreplacements score measurable_score
  have hbound := hv (1 / 2) (by norm_num [Set.mem_Icc])
  have hset : {ω | digitalTwinPValue 3 (score (X ω) (Y ω))
      (fun k => score (twins k ω) (Y ω)) ≤ 1 / 2} =
      {ω | (Finset.univ.filter fun k => score (X ω) (Y ω) ≤ score (twins k ω) (Y ω)).card ≤ 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, digitalTwinPValue]
    norm_num only [Nat.cast_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 3 + 1)]
    constructor
    · intro h
      have hc : (((Finset.univ.filter fun k =>
          score (X ω) (Y ω) ≤ score (twins k ω) (Y ω)).card : ℕ) : ℝ) ≤ 1 := by linarith
      exact_mod_cast hc
    · intro h
      have hc : (((Finset.univ.filter fun k =>
          score (X ω) (Y ω) ≤ score (twins k ω) (Y ω)).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
  rwa [hset] at hbound

end DomainsTest.Biology.HaldaneDigitalTwin
