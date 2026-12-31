/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
import MathlibExt.InformationTheory.BinaryRelativeEntropy
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder

/-!
# Relative entropy between Bernoulli laws on the reals

For `p, q ∈ [0, 1]`, the real Bernoulli law `B(p) = (1 - p) δ₀ + p δ₁` has the same
Kullback–Leibler divergence (using natural logarithms, i.e., in nats) as the Boolean Bernoulli law
(via `MathlibExt.InformationTheory.klDiv_bernoulliMeasure`). This transfers the binary relative
entropy specification, finiteness criterion, and absolute-continuity characterization to `ℝ`.

## References

* [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 14.2, Theorem 14.1, (14.4) and the formula for `D(B(p), B(q))` identified with
  `d(p, q)` of Definition 10.1][lattimore2020bandit].
* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (prepublication author
  edition of 16 August 2024), Example 2.1, equation (2.6)][polyanskiy2024itbook].
-/

@[expose] public section

open scoped ENNReal MeasureTheory

namespace MathlibExt.InformationTheory

private lemma weight_eq_zero {r : unitInterval} :
    (unitInterval.toNNReal r : ℝ≥0∞) = 0 ↔ r = 0 := by
  rw [ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal]
  exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩

private lemma bernoulliMeasure_real_apply (r : unitInterval) {s : Set ℝ} (hs : MeasurableSet s) :
    ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) r s =
      (unitInterval.toNNReal r : ℝ≥0∞) * s.indicator 1 1 +
        (unitInterval.toNNReal (unitInterval.symm r) : ℝ≥0∞) * s.indicator 1 0 := by
  rw [ProbabilityTheory.bernoulliMeasure, add_apply, smul_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply' _ hs, MeasureTheory.Measure.dirac_apply' _ hs,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]

/-- A real Bernoulli law `B(p)` fails to be absolutely continuous with respect to `B(q)` precisely
when `q ∈ {0, 1}` and `p ≠ q`. -/
theorem not_ac_bernoulliReal_iff (p q : unitInterval) :
    ((q = 0 ∨ q = 1) ∧ p ≠ q) ↔
      ¬ (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) p) ≪
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q) := by
  constructor
  · rintro ⟨rfl | rfl, hpq⟩ hac
    · have h0 : ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0 {1} = 0 := by
        rw [bernoulliMeasure_real_apply 0 (measurableSet_singleton 1)]
        simp
      have hp0 := hac h0
      rw [bernoulliMeasure_real_apply p (measurableSet_singleton 1)] at hp0
      simp only [Set.indicator_of_mem (Set.mem_singleton _),
        Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({1} : Set ℝ)),
        Pi.one_apply, mul_one, mul_zero, add_zero, weight_eq_zero] at hp0
      exact hpq hp0
    · have h0 : ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 1 {0} = 0 := by
        rw [bernoulliMeasure_real_apply 1 (measurableSet_singleton 0)]
        simp
      have hp1 := hac h0
      rw [bernoulliMeasure_real_apply p (measurableSet_singleton 0)] at hp1
      simp only [Set.indicator_of_mem (Set.mem_singleton _),
        Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ)),
        Pi.one_apply, mul_one, mul_zero, zero_add, weight_eq_zero,
        unitInterval.symm_eq_zero] at hp1
      exact hpq hp1
  · intro hnac
    by_contra h
    push Not at h
    apply hnac
    by_cases hq0 : q = 0
    · have hpq : p = q := h (.inl hq0)
      subst hpq
      exact MeasureTheory.Measure.AbsolutelyContinuous.rfl
    · by_cases hq1 : q = 1
      · have hpq : p = q := h (.inr hq1)
        subst hpq
        exact MeasureTheory.Measure.AbsolutelyContinuous.rfl
      · refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs hqs => ?_
        rw [bernoulliMeasure_real_apply q hs] at hqs
        rw [bernoulliMeasure_real_apply p hs]
        have h1_not : (1 : ℝ) ∉ s := by
          intro h1
          simp only [Set.indicator_of_mem h1, Pi.one_apply, mul_one, add_eq_zero] at hqs
          exact hq0 (weight_eq_zero.mp hqs.1)
        have h0_not : (0 : ℝ) ∉ s := by
          intro h0
          simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one, add_eq_zero] at hqs
          exact hq1 (unitInterval.symm_eq_zero.mp (weight_eq_zero.mp hqs.2))
        simp [Set.indicator_of_notMem h1_not, Set.indicator_of_notMem h0_not]

end MathlibExt.InformationTheory

namespace InformationTheory

/-- Relative entropy between Bernoulli laws on the reals equals binary relative entropy.
For `p, q ∈ [0, 1]`, let `B(p) = (1 - p) δ₀ + p δ₁` be the Bernoulli law on `ℝ`
with its Borel σ-algebra. Measuring divergence with natural logarithms (in nats),
`D(B(p) ‖ B(q)) = d(p, q)` in `(-∞, ∞]`, so `d(p, q) ≥ 0`; the divergence is infinite
exactly when `q ∈ {0, 1}` and `p ≠ q`, that is, when `B(p)` is not absolutely
continuous with respect to `B(q)`.

Sources: [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
Section 14.2, Theorem 14.1, (14.4) and the formula for `D(B(p), B(q))` identified with `d(p, q)`
of Definition 10.1][lattimore2020bandit]; [Y. Polyanskiy and Y. Wu, *Information Theory: From
Coding to Learning* (prepublication author edition of 16 August 2024), Example 2.1, equation
(2.6)][polyanskiy2024itbook]. -/
theorem klDiv_bernoulliReal_eq_binaryRelativeEntropy (p q : unitInterval) :
    ((klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) p)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q) : EReal) =
      binaryRelativeEntropy p q) ∧
    (0 ≤ binaryRelativeEntropy p q) ∧
    (klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) p)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q) = ∞ ↔
      ((q = 0 ∨ q = 1) ∧ p ≠ q)) ∧
    (((q = 0 ∨ q = 1) ∧ p ≠ q) ↔
      ¬ (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) p) ≪
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) q)) := by
  have hkl := MathlibExt.InformationTheory.klDiv_bernoulliMeasure
    (by norm_num : (1 : ℝ) ≠ 0) p q
  have hspec := binaryRelativeEntropy_spec p q
  refine ⟨?_, hspec.2.2.2.2.2.2.2.2.2, ?_,
    MathlibExt.InformationTheory.not_ac_bernoulliReal_iff p q⟩
  · rw [hkl]
    exact hspec.2.2.2.2.2.2.2.2.1.symm
  · rw [hkl, MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff]
    constructor
    · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩)
      · exact ⟨.inl rfl, hp⟩
      · exact ⟨.inr rfl, hp⟩
    · rintro ⟨rfl | rfl, hp⟩
      · exact .inl ⟨rfl, hp⟩
      · exact .inr ⟨rfl, hp⟩

end InformationTheory
