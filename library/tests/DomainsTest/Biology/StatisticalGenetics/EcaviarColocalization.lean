/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.EcaviarColocalization

/-!
# Tests for eCAVIAR colocalization posterior probability

On two variants with uniform priors and variant-dependent likelihoods, the
colocalization posterior of each variant is the product of its single-study
inclusion probabilities, and the locus is called colocalized exactly when some
variant's product is above the threshold. Concrete values pin the instance down:
variant `0` has inclusion probabilities `3/4` and `1/2` with colocalization
posterior `3/8`, while variant `1`'s product of inclusion probabilities is
exactly `1/3`.

Sources: F. Hormozdiari et al., "Colocalization of GWAS and eQTL signals detects
target genes", American Journal of Human Genetics 99 (2016), 1245–1260, Material
and Methods, Equations 5–8, https://doi.org/10.1016/j.ajhg.2016.10.003.
-/

namespace DomainsTest.Biology.EcaviarColocalization

open WantedExt.Biology.EcaviarColocalizationWanted
open MathlibExt.Biology.StatisticalGenetics.FineMapping
open scoped NNReal

/-- Uniform prior over binary configurations on two variants, for the GWAS study. -/
private noncomputable def testPriorG : PriorWeights (Fin 2 → Bool) :=
  { weight := fun _ => (1 / 4 : ℝ)
    weight_nonneg := fun _ => by norm_num
    sum_weight := by simp [Finset.sum_const, Finset.card_univ] }

/-- Uniform prior over binary configurations on two variants, for the eQTL study. -/
private noncomputable def testPriorE : PriorWeights (Fin 2 → Bool) :=
  { weight := fun _ => (1 / 4 : ℝ)
    weight_nonneg := fun _ => by norm_num
    sum_weight := by simp [Finset.sum_const, Finset.card_univ] }

/-- Uniform joint prior over pairs of binary configurations. -/
private noncomputable def testPriorJoint :
    PriorWeights ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
  { weight := fun _ => (1 / 16 : ℝ)
    weight_nonneg := fun _ => by norm_num
    sum_weight := by simp [Finset.sum_const, Finset.card_univ] }

/-- GWAS likelihood favoring configurations where variant `0` is causal. -/
private noncomputable def testLikelihoodG : Unit → (Fin 2 → Bool) → ℝ≥0 :=
  fun _ c => if c 0 then 3 else 1

/-- eQTL likelihood favoring configurations where variant `1` is causal. -/
private noncomputable def testLikelihoodE : Unit → (Fin 2 → Bool) → ℝ≥0 :=
  fun _ c => if c 1 then 2 else 1

/-- Joint likelihood as the product of the single-study likelihoods. -/
private noncomputable def testLikelihoodJoint :
    Unit → Unit → ((Fin 2 → Bool) × (Fin 2 → Bool)) → ℝ≥0 :=
  fun _ _ p => testLikelihoodG () p.1 * testLikelihoodE () p.2

/-- The joint prior is the product of the single-study priors. -/
private theorem testPrior_fact : ∀ cG cE : Fin 2 → Bool,
    testPriorJoint (cG, cE) = testPriorG cG * testPriorE cE := by
  intro cG cE
  simp [testPriorG, testPriorE, testPriorJoint]
  norm_num

/-- The joint likelihood is the product of the single-study likelihoods. -/
private theorem testLikelihood_fact : ∀ cG cE : Fin 2 → Bool,
    testLikelihoodJoint () () (cG, cE) =
      testLikelihoodG () cG * testLikelihoodE () cE :=
  fun _ _ => rfl

/-- GWAS likelihoods are strictly positive. -/
private theorem testLikelihoodG_pos : ∀ c : Fin 2 → Bool,
    0 < ((testLikelihoodG () c : ℝ≥0) : ℝ) := by
  intro c
  by_cases h : c 0 <;> simp [testLikelihoodG, h]

/-- eQTL likelihoods are strictly positive. -/
private theorem testLikelihoodE_pos : ∀ c : Fin 2 → Bool,
    0 < ((testLikelihoodE () c : ℝ≥0) : ℝ) := by
  intro c
  by_cases h : c 1 <;> simp [testLikelihoodE, h]

/-- GWAS evidence is strictly positive. -/
private theorem testEvidenceG :
    0 < ∑ c, testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) :=
  testPriorG.evidence_pos testLikelihoodG_pos

/-- eQTL evidence is strictly positive. -/
private theorem testEvidenceE :
    0 < ∑ c, testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) :=
  testPriorE.evidence_pos testLikelihoodE_pos

/-- Sums over binary configurations on two variants, enumerated explicitly. -/
private theorem sum_fin2_bool (g : (Fin 2 → Bool) → ℝ) :
    (∑ c, g c) =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm g, Fintype.sum_prod_type]
  simp [finTwoArrowEquiv]
  ring

/-- The GWAS prior-weighted likelihood at each configuration. -/
private theorem testWBG (c : Fin 2 → Bool) :
    testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) =
      (1 / 4 : ℝ) * (if c 0 then 3 else 1) := by
  by_cases h : c 0 <;> simp [testPriorG, testLikelihoodG, h]

/-- The eQTL prior-weighted likelihood at each configuration. -/
private theorem testWBE (c : Fin 2 → Bool) :
    testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) =
      (1 / 4 : ℝ) * (if c 1 then 2 else 1) := by
  by_cases h : c 1 <;> simp [testPriorE, testLikelihoodE, h]

/-- The GWAS evidence sums to `2`. -/
private theorem testEvidenceG_val :
    (∑ c, testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ)) = 2 := by
  simp only [testWBG]
  rw [sum_fin2_bool]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The eQTL evidence sums to `3/2`. -/
private theorem testEvidenceE_val :
    (∑ c, testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ)) = 3 / 2 := by
  simp only [testWBE]
  rw [sum_fin2_bool]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Numerator of the GWAS inclusion probability of variant `0`. -/
private theorem testNumG0 :
    (∑ c, if c 0 then testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) else 0) =
      3 / 2 := by
  simp only [testWBG]
  rw [sum_fin2_bool]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Numerator of the GWAS inclusion probability of variant `1`. -/
private theorem testNumG1 :
    (∑ c, if c 1 then testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) else 0) = 1 := by
  simp only [testWBG]
  rw [sum_fin2_bool]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Numerator of the eQTL inclusion probability of variant `0`. -/
private theorem testNumE0 :
    (∑ c, if c 0 then testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) else 0) =
      3 / 4 := by
  simp only [testWBE]
  rw [sum_fin2_bool]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Numerator of the eQTL inclusion probability of variant `1`. -/
private theorem testNumE1 :
    (∑ c, if c 1 then testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) else 0) = 1 := by
  simp only [testWBE]
  rw [sum_fin2_bool]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Variant `0` has GWAS inclusion probability `3/4`. -/
private theorem testInclG0 :
    inclusionProbability testPriorG (testLikelihoodG ()) 0 = 3 / 4 := by
  unfold inclusionProbability pip normalizedWeightedEvidence
  have hIf : ∀ c : Fin 2 → Bool, (if c 0 then testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) / (∑ k, testPriorG k * ((testLikelihoodG () k : ℝ≥0) : ℝ)) else 0) =
      (if c 0 then testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) else 0) / (∑ k, testPriorG k * ((testLikelihoodG () k : ℝ≥0) : ℝ)) := by
    intro c
    by_cases h : c 0 <;> simp [h]
  simp only [hIf, ← Finset.sum_div Finset.univ]
  rw [testNumG0, testEvidenceG_val]
  norm_num

/-- Variant `1` has GWAS inclusion probability `1/2`. -/
private theorem testInclG1 :
    inclusionProbability testPriorG (testLikelihoodG ()) 1 = 1 / 2 := by
  unfold inclusionProbability pip normalizedWeightedEvidence
  have hIf : ∀ c : Fin 2 → Bool, (if c 1 then testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) / (∑ k, testPriorG k * ((testLikelihoodG () k : ℝ≥0) : ℝ)) else 0) =
      (if c 1 then testPriorG c * ((testLikelihoodG () c : ℝ≥0) : ℝ) else 0) / (∑ k, testPriorG k * ((testLikelihoodG () k : ℝ≥0) : ℝ)) := by
    intro c
    by_cases h : c 1 <;> simp [h]
  simp only [hIf, ← Finset.sum_div Finset.univ]
  rw [testNumG1, testEvidenceG_val]

/-- Variant `0` has eQTL inclusion probability `1/2`. -/
private theorem testInclE0 :
    inclusionProbability testPriorE (testLikelihoodE ()) 0 = 1 / 2 := by
  unfold inclusionProbability pip normalizedWeightedEvidence
  have hIf : ∀ c : Fin 2 → Bool, (if c 0 then testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) / (∑ k, testPriorE k * ((testLikelihoodE () k : ℝ≥0) : ℝ)) else 0) =
      (if c 0 then testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) else 0) / (∑ k, testPriorE k * ((testLikelihoodE () k : ℝ≥0) : ℝ)) := by
    intro c
    by_cases h : c 0 <;> simp [h]
  simp only [hIf, ← Finset.sum_div Finset.univ]
  rw [testNumE0, testEvidenceE_val]
  norm_num

/-- Variant `1` has eQTL inclusion probability `2/3`. -/
private theorem testInclE1 :
    inclusionProbability testPriorE (testLikelihoodE ()) 1 = 2 / 3 := by
  unfold inclusionProbability pip normalizedWeightedEvidence
  have hIf : ∀ c : Fin 2 → Bool, (if c 1 then testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) / (∑ k, testPriorE k * ((testLikelihoodE () k : ℝ≥0) : ℝ)) else 0) =
      (if c 1 then testPriorE c * ((testLikelihoodE () c : ℝ≥0) : ℝ) else 0) / (∑ k, testPriorE k * ((testLikelihoodE () k : ℝ≥0) : ℝ)) := by
    intro c
    by_cases h : c 1 <;> simp [h]
  simp only [hIf, ← Finset.sum_div Finset.univ]
  rw [testNumE1, testEvidenceE_val]
  norm_num

/-- Variant `0` has colocalization posterior `3/8`. -/
private theorem testClpp0 :
    clpp testPriorJoint (testLikelihoodJoint () ()) 0 = 3 / 8 := by
  have h := (clpp_eq_mul_inclusionProbability testPriorG testPriorE testPriorJoint
    testLikelihoodG testLikelihoodE testLikelihoodJoint () () (0 : ℝ)
    testPrior_fact testLikelihood_fact testEvidenceG testEvidenceE).1 0
  rw [h, testInclG0, testInclE0]
  norm_num

/-- Variant `1`'s product of inclusion probabilities is exactly `1/3`. -/
private theorem testProduct1 :
    inclusionProbability testPriorG (testLikelihoodG ()) 1 *
      inclusionProbability testPriorE (testLikelihoodE ()) 1 = 1 / 3 := by
  rw [testInclG1, testInclE1]
  norm_num

/-- The locus is colocalized at threshold `1/3`, witnessed by variant `0`. -/
example : ∃ i, (1 / 3 : ℝ) < clpp testPriorJoint (testLikelihoodJoint () ()) i :=
  ⟨0, by rw [testClpp0]; norm_num⟩

/-- Variant `1`'s product is not strictly above the threshold `1/3`. -/
example : ¬ (1 / 3 : ℝ) < inclusionProbability testPriorG (testLikelihoodG ()) 1 *
    inclusionProbability testPriorE (testLikelihoodE ()) 1 := by
  rw [testProduct1]
  norm_num

/-- Colocalization posterior of variant `0` is the product of its inclusion probabilities. -/
example : clpp testPriorJoint (testLikelihoodJoint () ()) 0 =
    inclusionProbability testPriorG (testLikelihoodG ()) 0 *
      inclusionProbability testPriorE (testLikelihoodE ()) 0 :=
  (clpp_eq_mul_inclusionProbability testPriorG testPriorE testPriorJoint
    testLikelihoodG testLikelihoodE testLikelihoodJoint () () (0 : ℝ)
    testPrior_fact testLikelihood_fact testEvidenceG testEvidenceE).1 0

/-- Colocalization posterior of variant `1` is the product of its inclusion probabilities. -/
example : clpp testPriorJoint (testLikelihoodJoint () ()) 1 =
    inclusionProbability testPriorG (testLikelihoodG ()) 1 *
      inclusionProbability testPriorE (testLikelihoodE ()) 1 :=
  (clpp_eq_mul_inclusionProbability testPriorG testPriorE testPriorJoint
    testLikelihoodG testLikelihoodE testLikelihoodJoint () () (0 : ℝ)
    testPrior_fact testLikelihood_fact testEvidenceG testEvidenceE).1 1

/-- The locus is colocalized exactly when some variant's product is above threshold. -/
example : ((∃ i, (1 / 3 : ℝ) < clpp testPriorJoint (testLikelihoodJoint () ()) i) ↔
    ∃ i, (1 / 3 : ℝ) < inclusionProbability testPriorG (testLikelihoodG ()) i *
      inclusionProbability testPriorE (testLikelihoodE ()) i) :=
  (clpp_eq_mul_inclusionProbability testPriorG testPriorE testPriorJoint
    testLikelihoodG testLikelihoodE testLikelihoodJoint () () (1 / 3 : ℝ)
    testPrior_fact testLikelihood_fact testEvidenceG testEvidenceE).2

end DomainsTest.Biology.EcaviarColocalization
