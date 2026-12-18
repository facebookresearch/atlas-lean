/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.PairedABTest
public import MathlibExtTest.Probability.Statistics.Sequential.PairedModel

/-!
# Tests for the always-valid paired A/B test

The confidence set at time `0` is the whole line; rejection is `|S n|` exceeding the radius; the
interval form at time `1`; the bounded-observation corollaries at a random time; the e-process
starts at `1`; and every axiom report is pinned. Each of the twelve theorems is also applied to
the concrete paired model of `MathlibExtTest.PairedModel`: independent rounds, each a pair drawn
from a law on the unit square under which the two observations of a pair may be dependent, so
that the contrasts fluctuate; and, for the null, the coin pairs, where a fair coin chooses which
variant converts. The random inspection time `stopAfterWin` stops after one round when variant
`A` won it and after five rounds otherwise.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.PairedABTest

open MathlibExt.Probability.Statistics

/-- At time `0` the confidence set is the whole line when `t > 0` and `0 < α ≤ 2`. -/
example {Ω : Type*} (c : ℝ≥0) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (hα2 : α ≤ 2)
    (A B : ℕ → Ω → ℝ) (ω : Ω) : pairedContrastConfSeq c t α A B 0 ω = Set.univ := by
  ext θ
  simp only [pairedContrastConfSeq, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
    zero_mul, sub_zero, abs_zero, mul_zero, zero_div, zero_add, Set.mem_ofPred_eq,
    Set.mem_univ, iff_true]
  exact div_nonneg (log_nonneg (by rw [le_div_iff₀ hα]; linarith)) ht.le

/-- The test rejects exactly when `|S n|` exceeds the radius `t c n / 2 + log (2 / α) / t`. -/
example {Ω : Type*} (c : ℝ≥0) (t α : ℝ) (A B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (0 : ℝ) ∉ pairedContrastConfSeq c t α A B n ω ↔
      t * c * n / 2 + log (2 / α) / t < |∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)| := by
  simp [pairedContrastConfSeq]

/-- At time `1` the confidence set is the interval around the first contrast. -/
example {Ω : Type*} (c : ℝ≥0) {t : ℝ} (ht : 0 < t) (α : ℝ) (A B : ℕ → Ω → ℝ) (ω : Ω) :
    pairedContrastConfSeq c t α A B 1 ω =
      Set.Icc (A 1 ω - B 1 ω - (t * c / 2 + log (2 / α) / t))
        (A 1 ω - B 1 ω + (t * c / 2 + log (2 / α) / t)) := by
  rw [pairedContrastConfSeq_eq_Icc c ht α A B le_rfl ω]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {A B : ℕ → Ω → ℝ}

/-- Observations in `[0, 1]` with equal conditional means: the test stopped at any random time
rejects with probability at most `α`. -/
example (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hA01 : ∀ i, ∀ᵐ ω ∂μ, A (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hB01 : ∀ i, ∀ᵐ ω ∂μ, B (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω | ℱ i] =ᵐ[μ] 0)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (T : Ω → ℕ) :
    μ.real {ω | (0 : ℝ) ∉ pairedContrastConfSeq 1 t α A B (T ω) ω} ≤ α := by
  refine le_trans (measureReal_mono ?_) (pairedABTest_typeI_of_mem_Icc hA hB hA01 hB01 hmean ht hα)
  intro ω hω
  exact ⟨T ω, hω⟩

/-- Observations in `[0, 1]` with conditional mean contrast `Δ`: coverage at any random time. -/
example (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hA01 : ∀ i, ∀ᵐ ω ∂μ, A (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hB01 : ∀ i, ∀ᵐ ω ∂μ, B (i + 1) ω ∈ Set.Icc (0 : ℝ) 1) {Δ : ℝ}
    (hmean : ∀ i, μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω | ℱ i] =ᵐ[μ] fun _ ↦ Δ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (T : Ω → ℕ) :
    1 - α ≤ μ.real {ω | Δ ∈ pairedContrastConfSeq 1 t α A B (T ω) ω} :=
  pairedContrastConfSeq_coverage_at hA hB
    (hasCondSubgaussianMGF_pairedContrast_of_mem_Icc hA hB hA01 hB01 hmean) ht hα T

section ConcreteModel

open MathlibExtTest.PairedModel

/-- A data-dependent inspection time: stop after one round if variant `A` won it, and after five
rounds otherwise. -/
noncomputable def stopAfterWin (ω : ℕ → ℝ × ℝ) : ℕ := if (ω 1).2 < (ω 1).1 then 1 else 5

/-- Concrete instance: after one round in which variant `A` converted and `B` did not, the
confidence set is the interval of half-width `t / 2 + log (2 / α) / t` around `1`. -/
example {t : ℝ} (ht : 0 < t) (α : ℝ) (ω : ℕ → ℝ × ℝ) (h1 : ω 1 = (1, 0)) :
    pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) 1 ω =
      Set.Icc (1 - (t / 2 + log (2 / α) / t)) (1 + (t / 2 + log (2 / α) / t)) := by
  rw [pairedContrastConfSeq_eq_Icc 1 ht α _ _ le_rfl ω]
  simp [h1]

variable (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
  (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

include hν in
/-- Concrete instance: in the paired model the mean contrast `∫ (x.1 - x.2) dν` ever leaves the
confidence sequence with probability at most `α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {ω | ∃ n, (∫ x, (x.1 - x.2) ∂ν) ∉
      pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) n ω} ≤ α :=
  measureReal_exists_not_mem_pairedContrastConfSeq_le stronglyAdapted_fst stronglyAdapted_snd
    (hasCondSubgaussianMGF_centred ν hν) ht hα

include hν in
/-- Concrete instance: in the paired model the confidence sequence covers the mean contrast at
every time simultaneously with probability at least `1 - α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    1 - α ≤ (Measure.infinitePi fun _ : ℕ ↦ ν).real {ω | ∀ n, (∫ x, (x.1 - x.2) ∂ν) ∈
      pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) n ω} :=
  pairedContrastConfSeq_coverage stronglyAdapted_fst stronglyAdapted_snd
    (hasCondSubgaussianMGF_centred ν hν) ht hα

include hν in
/-- Concrete instance: in the paired model the confidence set at the data-dependent time
`stopAfterWin` covers the mean contrast with probability at least `1 - α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    1 - α ≤ (Measure.infinitePi fun _ : ℕ ↦ ν).real {ω | (∫ x, (x.1 - x.2) ∂ν) ∈
      pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) (stopAfterWin ω) ω} :=
  pairedContrastConfSeq_coverage_at stronglyAdapted_fst stronglyAdapted_snd
    (hasCondSubgaussianMGF_centred ν hν) ht hα stopAfterWin

include hν in
/-- Concrete instance: the paired model with a law on the unit square satisfies the hypotheses
of the bounded coverage theorem for its mean contrast. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    1 - α ≤ (Measure.infinitePi fun _ : ℕ ↦ ν).real {ω | ∀ n, (∫ x, (x.1 - x.2) ∂ν) ∈
      pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) n ω} :=
  pairedContrastConfSeq_coverage_of_mem_Icc stronglyAdapted_fst stronglyAdapted_snd
    (fun i ↦ by filter_upwards [ae_mem_unitSquare ν hν (i + 1)] with ω hω using hω.1)
    (fun i ↦ by filter_upwards [ae_mem_unitSquare ν hν (i + 1)] with ω hω using hω.2)
    (condExp_contrast ν) ht hα

/-- Concrete instance: under the coin pairs, the contrasts centred at `0` are conditionally
sub-Gaussian with variance proxy `1`, from the bounded-contrast lemma. -/
example (i : ℕ) :
    HasCondSubgaussianMGF (roundsFiltration i) (roundsFiltration.le i)
      (fun ω : ℕ → ℝ × ℝ ↦ (ω (i + 1)).1 - (ω (i + 1)).2 - 0) 1
      (Measure.infinitePi fun _ : ℕ ↦ coinPairs) :=
  hasCondSubgaussianMGF_pairedContrast_of_mem_Icc stronglyAdapted_fst stronglyAdapted_snd
    (fun i ↦ by
      filter_upwards [ae_mem_unitSquare coinPairs coinPairs_ae_mem (i + 1)] with ω hω using hω.1)
    (fun i ↦ by
      filter_upwards [ae_mem_unitSquare coinPairs coinPairs_ae_mem (i + 1)] with ω hω using hω.2)
    (fun i ↦ by simpa only [integral_contrast_coinPairs] using condExp_contrast coinPairs i) i

/-- Concrete instance: under the coin pairs (equal conversion rates), the two-sided test ever
rejects with probability at most `α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (Measure.infinitePi fun _ : ℕ ↦ coinPairs).real {ω | ∃ n, (0 : ℝ) ∉
      pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) n ω} ≤ α :=
  pairedABTest_typeI stronglyAdapted_fst stronglyAdapted_snd hasCondSubgaussianMGF_coinPairs ht hα

/-- Concrete instance: under the coin pairs, the two-sided test inspected at the data-dependent
time `stopAfterWin` rejects with probability at most `α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (Measure.infinitePi fun _ : ℕ ↦ coinPairs).real {ω | (0 : ℝ) ∉
      pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) (stopAfterWin ω) ω}
      ≤ α :=
  pairedABTest_typeI_at stronglyAdapted_fst stronglyAdapted_snd hasCondSubgaussianMGF_coinPairs
    ht hα stopAfterWin

/-- Concrete instance: under the coin pairs, the contrast sum ever reaches the one-sided
boundary `t n / 2 + log (1 / α) / t` with probability at most `α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (Measure.infinitePi fun _ : ℕ ↦ coinPairs).real {ω | ∃ n : ℕ, t * n / 2 + log (1 / α) / t
      ≤ ∑ i ∈ Finset.range n, ((ω (i + 1)).1 - (ω (i + 1)).2)} ≤ α := by
  simpa only [NNReal.coe_one, mul_one] using
    pairedABTest_oneSided_typeI stronglyAdapted_fst stronglyAdapted_snd
      hasCondSubgaussianMGF_coinPairs ht hα

/-- Concrete instance: the coin pairs satisfy the hypotheses of the bounded test (values in the
unit square, conditional mean contrast `0`), so the test ever rejects with probability at most
`α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (Measure.infinitePi fun _ : ℕ ↦ coinPairs).real {ω | ∃ n, (0 : ℝ) ∉
      pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) n ω} ≤ α :=
  pairedABTest_typeI_of_mem_Icc stronglyAdapted_fst stronglyAdapted_snd
    (fun i ↦ by
      filter_upwards [ae_mem_unitSquare coinPairs coinPairs_ae_mem (i + 1)] with ω hω using hω.1)
    (fun i ↦ by
      filter_upwards [ae_mem_unitSquare coinPairs coinPairs_ae_mem (i + 1)] with ω hω using hω.2)
    (fun i ↦ by
      have h := condExp_contrast coinPairs i
      rw [integral_contrast_coinPairs] at h
      exact h) ht hα

/-- Concrete instance: under the coin pairs the two-sided e-process is a test supermartingale
for the natural filtration of the rounds. -/
example (t : ℝ) :
    MultipleTesting.IsTestSupermartingale (Measure.infinitePi fun _ : ℕ ↦ coinPairs)
      roundsFiltration
      (pairedContrastEProcess 1 t (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2)) :=
  isTestSupermartingale_pairedContrastEProcess stronglyAdapted_fst stronglyAdapted_snd
    hasCondSubgaussianMGF_coinPairs t

/-- Concrete instance: under the coin pairs, the e-process p-value read at the data-dependent
time `stopAfterWin` is a valid p-value. -/
example (t : ℝ) :
    MultipleTesting.IsValidPValue (Measure.infinitePi fun _ : ℕ ↦ coinPairs)
      (fun ω ↦ (max (pairedContrastEProcess 1 t (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2)
        (stopAfterWin ω) ω) 1)⁻¹) :=
  pairedABTest_isValidPValue_at stronglyAdapted_fst stronglyAdapted_snd
    hasCondSubgaussianMGF_coinPairs t stopAfterWin

end ConcreteModel

/-- The paired-contrast e-process starts at `1`. -/
example (c : ℝ≥0) (t : ℝ) (ω : Ω) : pairedContrastEProcess c t A B 0 ω = 1 := by
  simp [pairedContrastEProcess]

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_eq_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_eq_Icc

/-- info: 'MathlibExt.Probability.Statistics.measureReal_exists_not_mem_pairedContrastConfSeq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_exists_not_mem_pairedContrastConfSeq_le

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_coverage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_coverage

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_coverage_at' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_coverage_at

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_typeI' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_typeI

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_typeI_at' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_typeI_at

/-- info: 'MathlibExt.Probability.Statistics.hasCondSubgaussianMGF_pairedContrast_of_mem_Icc'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCondSubgaussianMGF_pairedContrast_of_mem_Icc

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_coverage_of_mem_Icc' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_coverage_of_mem_Icc

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_typeI_of_mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_typeI_of_mem_Icc

/-- info: 'MathlibExt.Probability.Statistics.isTestSupermartingale_pairedContrastEProcess'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isTestSupermartingale_pairedContrastEProcess

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_isValidPValue_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_isValidPValue_at

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_oneSided_typeI' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_oneSided_typeI

end MathlibExtTest.PairedABTest
