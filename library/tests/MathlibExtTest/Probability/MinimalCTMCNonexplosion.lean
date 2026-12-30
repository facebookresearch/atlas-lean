/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MinimalCTMCNonexplosion
public import Mathlib.Probability.ProductMeasure

/-!
# A unit-rate pure-birth chain on the natural numbers

From state $i$ the successive states are $i,i+1,\ldots$, with independent exponential holding
times. We verify the input law for this explicit probability measure before applying non-explosion.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MinimalCTMCNonexplosionTest

private def birth (j k : ℕ) : ℝ := if k = j then -1 else if k = j + 1 then 1 else 0

private lemma birth_jump (j k : ℕ) :
    minimalCTMCJumpProbability birth (fun _ => 1) j k = if k = j + 1 then 1 else 0 := by
  delta minimalCTMCJumpProbability
  by_cases hj : k = j <;> by_cases hk : k = j + 1 <;> simp_all [birth, eq_comm]

private local instance unitHoldingProb : IsProbabilityMeasure (minimalCTMCHoldingMeasure 1) := by
  have hprob := isProbabilityMeasure_expMeasure (r := 1) one_pos
  delta minimalCTMCHoldingMeasure
  simpa using (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_ofReal.aemeasurable).2 hprob

private noncomputable abbrev holds := Measure.infinitePi fun _ : ℕ => minimalCTMCHoldingMeasure 1

private lemma prefix_mass (n : ℕ) (B : Fin n → Set ℝ≥0∞) (hB : ∀ k, MeasurableSet (B k)) :
    holds {x | ∀ k : Fin n, x k ∈ B k} = ∏ k, minimalCTMCHoldingMeasure 1 (B k) := by
  let D (k : ℕ) := if h : k < n then B ⟨k, h⟩ else univ
  have hbox : {x | ∀ k : Fin n, x k ∈ B k} = ((Finset.range n : Finset ℕ) : Set ℕ).pi D := by
    ext x
    simp +contextual [Set.mem_pi, Fin.forall_iff, D]
  have hD (k : ℕ) (hk : k ∈ Finset.range n) : MeasurableSet (D k) := by
    simpa [D, Finset.mem_range.mp hk] using hB ⟨k, Finset.mem_range.mp hk⟩
  rw [hbox, Measure.infinitePi_pi _ hD,
    ← Fin.prod_univ_eq_prod_range (fun k => minimalCTMCHoldingMeasure 1 (D k))]
  simp [D]

private lemma jump_prefix {i n : ℕ} {y : Fin (n + 1) → ℕ} :
    (∀ k : Fin (n + 1), i + k = y k) ↔
      i = y 0 ∧ ∀ k : Fin n, y k.succ = y k.castSucc + 1 := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun k => ?_⟩
    rw [← h k.succ, ← h k.castSucc]
    rfl
  · rintro ⟨h0, hs⟩ k
    induction k using Fin.induction with
    | zero => simpa using h0
    | succ k hk => rw [hs k, ← hk]; rfl

private noncomputable abbrev law (i : ℕ) := (Measure.dirac (fun k : ℕ => i + k)).prod holds

private lemma birth_input (i : ℕ) : HasMinimalCTMCInputLaw birth (fun _ => 1)
    ⟨Measure.dirac i, inferInstance⟩ (law i) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro n y
    let A := {x : ℕ → ℕ | ∀ k : Fin (n + 1), x k = y k}
    have hA : MeasurableSet A := by
      simp only [A, Set.ofPred_forall]
      exact .iInter fun k => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    change law i (Prod.fst ⁻¹' A) = Measure.dirac i {y 0} * _
    rw [← Measure.map_apply measurable_fst hA]
    simp only [law, Measure.map_fst_prod, measure_univ, one_smul, birth_jump, Finset.prod_ite_zero,
      Finset.prod_const_one, Finset.mem_univ, forall_const]
    classical
    by_cases h0 : i = y 0 <;>
      simp [Measure.dirac_apply', hA, Set.indicator, A, jump_prefix, h0]
  · intro n B hB A hA
    let D := {x : ℕ → ℝ≥0∞ | ∀ k : Fin n, x k ∈ B k}
    change law i (A ×ˢ D) = _
    rw [Measure.prod_prod, prefix_mass n B hB]
    simp [law, mul_comm]

/-- **Bounded exit rates prevent explosion.** From any initial natural number $i$, the pure-birth
chain with jumps $j\mapsto j+1$ at rate one has infinite lifetime almost surely. -/
public theorem unitRatePureBirth (i : ℕ) :
    ((Measure.dirac (fun k : ℕ => i + k)).prod
      (Measure.infinitePi fun _ : ℕ => minimalCTMCHoldingMeasure 1))
      {ω | minimalCTMCExplosionTime ω = ∞} = 1 := by
  apply minimalCTMCExplosionTime_eq_top_of_bounded_exitRates birth (fun _ => 1) _ _ i _
    (birth_input i)
  · refine ⟨?_, ?_, ?_⟩
    · intro j k hjk
      by_cases hsucc : k = j + 1 <;> simp [birth, Ne.symm hjk, hsucc]
    · intro j
      simp [birth]
    · intro j
      apply (hasSum_ite_eq (j + 1) (1 : ℝ)).congr_fun
      intro k
      by_cases hk : k = j <;> simp [birth, hk]
  · refine ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    simp [birth]

-- The bound itself need not be strictly positive in the absorbing case.
example (i : ℕ) (μ : Measure ((ℕ → ℕ) × (ℕ → ℝ≥0∞)))
    (hμ : HasMinimalCTMCInputLaw (fun _ _ => 0) (fun _ => 0)
      ⟨Measure.dirac i, inferInstance⟩ μ) : μ {ω | minimalCTMCExplosionTime ω = ∞} = 1 := by
  apply minimalCTMCExplosionTime_eq_top_of_bounded_exitRates _ _ _ _ i μ hμ
  · simp
  · exact ⟨0, by simp⟩

end MinimalCTMCNonexplosionTest
