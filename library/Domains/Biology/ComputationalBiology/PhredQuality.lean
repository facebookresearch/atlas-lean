/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ReadMixtureContamination
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Phred quality scores and base-call error probabilities

A Phred quality score `Q` attached to a base call encodes the probability `e` that the call is
wrong through `Q = -10 log₁₀ e`, that is `e = 10 ^ (-Q / 10)`. Phred scores are nonnegative
integers, and they encode error probabilities `e ∈ (0, 1]`: the scores `10, 20, 30, 40` stand for
`e = 10⁻¹, 10⁻², 10⁻³, 10⁻⁴`, each increase of `10` in `Q` divides `e` by `10`, and the score
`-10 log₁₀ e` is strictly decreasing in `e`. Sanger FASTQ files store a score `Q` from `0` to `93`
as the printable ASCII character with code `Q + 33`. For independent base calls, the probability
that all are correct is `∏ᵢ (1 - 10 ^ (-Qᵢ / 10))`, with logarithm `∑ᵢ log (1 - 10 ^ (-Qᵢ / 10))`
when every `Qᵢ ≥ 1`. The error probability `10 ^ (-Q / 10)` is
`ReadMixtureContamination.phredErrorProb`.

## Main definitions and results

* `phredScore`: the Phred quality score `-10 log₁₀ e` of a base call with error probability `e`.
* `phredScore_spec`: the score and the error probability are inverse on integer scores, the error
  probabilities of the scores `10, 20, 30, 40`, the factor `10` per `10` points, the Sanger FASTQ
  character of a score, and the strict decrease of the score.
* `measureReal_iInter_compl_eq_prod_and_log_eq_sum`: the probability that independent base calls
  are all correct, and its logarithm.

## References

* B. Ewing and P. Green, "Base-calling of automated sequencer traces using phred. II. Error
  probabilities", *Genome Research* 8(3) (1998), 186–194, p. 186.
  https://doi.org/10.1101/gr.8.3.186
* J. Zhang, K. Kobert, T. Flouri and A. Stamatakis, "PEAR: a fast and accurate Illumina
  Paired-End reAd mergeR", *Bioinformatics* 30(5) (2014), 614–620, Section 2.1.
  https://doi.org/10.1093/bioinformatics/btt593
* P. J. A. Cock, C. J. Fields, N. Goto, M. L. Heuer and P. M. Rice, "The Sanger FASTQ file format
  for sequences with quality scores, and the Solexa/Illumina FASTQ variants", *Nucleic Acids
  Research* 38(6) (2010), 1767–1771, Equation 1, section "Sanger FASTQ format" and Table 1.
  https://doi.org/10.1093/nar/gkp1137
-/

open MeasureTheory ProbabilityTheory Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open scoped NNReal

namespace Domains.Biology.ComputationalBiology.PhredQuality

/-- **Phred quality score** (Ewing and Green 1998, p. 186; Cock et al. 2010, Equation 1; Zhang et
al. 2014, Section 2.1). A Phred quality score `Q` attached to a base call encodes the probability
`e ∈ (0, 1]` that the call is wrong through

`Q = -10 log₁₀ e`, that is `e = 10 ^ (-Q / 10)`.

Phred scores are nonnegative integers; the definition takes every real `e`. The scores
`10, 20, 30, 40` stand for `e = 10⁻¹, 10⁻², 10⁻³, 10⁻⁴`, each increase of `10` in `Q` divides `e`
by `10`, Sanger FASTQ files store a score `Q` from `0` to `93` as the character with code `Q + 33`,
the score is strictly decreasing in `e` on `(0, 1]`, and for independent calls the logarithm of the
probability that all are correct is `∑ᵢ log (1 - 10 ^ (-Qᵢ / 10))` when every `Qᵢ ≥ 1`;
`phredScore_spec` and `measureReal_iInter_compl_eq_prod_and_log_eq_sum` prove these, with the
error probability `10 ^ (-Q / 10)` of `ReadMixtureContamination.phredErrorProb`. Here `log₁₀` is
`Real.logb 10`; at `e = 0`, Lean's convention `Real.log 0 = 0` gives `0`. -/
@[expose] public noncomputable def phredScore (e : ℝ) : ℝ := -10 * Real.logb 10 e

/-- **Relations between the Phred quality score and the base-call error probability** (Zhang et
al. 2014, Section 2.1; Cock et al. 2010, Equation 1, section "Sanger FASTQ format" and Table 1).
Let `Q(e) = -10 log₁₀ e` be the Phred quality score of a base call with error probability `e`
(`phredScore`), and `e(Q) = 10 ^ (-Q / 10)` the error probability that a score `Q` encodes
(`ReadMixtureContamination.phredErrorProb`). Then:

1. for every score `Q ∈ ℤ≥0`, `0 < e(Q) ≤ 1`, and for every `e ∈ (0, 1]`, `Q(e) = Q` if and only
   if `e = e(Q)`;
2. `e(10) = 10⁻¹`, `e(20) = 10⁻²`, `e(30) = 10⁻³` and `e(40) = 10⁻⁴`, and `e(Q + 10) = e(Q) / 10`
   for every score `Q`;
3. Sanger FASTQ files, whose encoding Illumina CASAVA 1.8 uses (Zhang et al. 2014, Section 2.1),
   store a score `Q` from `0` to `93` as the printable ASCII character with code `Q + 33`, from
   `!` (code `33`) to `~` (code `126`): for `Q ≤ 93`, the character `Char.ofNat (Q + 33)` has code
   `Q + 33` and lies between `!` and `~`;
4. the score `e ↦ Q(e)` is strictly decreasing on `(0, 1]`.

Here `log₁₀` is `Real.logb 10` and `10 ^ x` is `Real.rpow`. -/
public theorem phredScore_spec :
    ((∀ Q : ℕ, 0 < phredErrorProb Q ∧ phredErrorProb Q ≤ 1) ∧
      ∀ (Q : ℕ) (e : ℝ), 0 < e → e ≤ 1 → (phredScore e = Q ↔ e = phredErrorProb Q)) ∧
      (phredErrorProb 10 = 10 ^ (-1 : ℤ) ∧ phredErrorProb 20 = 10 ^ (-2 : ℤ) ∧
        phredErrorProb 30 = 10 ^ (-3 : ℤ) ∧ phredErrorProb 40 = 10 ^ (-4 : ℤ) ∧
        ∀ Q : ℕ, phredErrorProb (Q + 10) = phredErrorProb Q / 10) ∧
      (∀ Q : ℕ, Q ≤ 93 → (Char.ofNat (Q + 33)).toNat = Q + 33 ∧ '!' ≤ Char.ofNat (Q + 33) ∧
        Char.ofNat (Q + 33) ≤ '~') ∧
      StrictAntiOn phredScore (Set.Ioc 0 1) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  -- The error probability `10 ^ (-Q / 10)` of a score `Q` is positive.
  have hpos : ∀ Q : ℝ≥0, 0 < phredErrorProb Q := fun Q ↦ Real.rpow_pos_of_pos (by norm_num) _
  have hval : ∀ (q : ℝ≥0) (n : ℤ), (q : ℝ) = -10 * n → phredErrorProb q = 10 ^ n := by
    intro q n hq
    rw [phredErrorProb, hq, ← Real.rpow_intCast]
    congr 1
    ring
  refine ⟨⟨fun Q ↦ ⟨hpos Q, phredErrorProb_le_one Q⟩, fun Q e he _ ↦ ?_⟩,
    ⟨hval 10 (-1) (by norm_num), hval 20 (-2) (by norm_num), hval 30 (-3) (by norm_num),
      hval 40 (-4) (by norm_num), fun Q ↦ ?_⟩, fun Q hQ ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · -- Item 1: `-10 log₁₀ e = Q` exactly when `log₁₀ e = -Q / 10`, that is `e = 10 ^ (-Q / 10)`.
    rw [phredScore, phredErrorProb, NNReal.coe_natCast, eq_comm (a := e),
      ← Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) he]
    constructor <;> intro h <;> linarith
  · -- Item 2: ten more points divide the error probability by `10`.
    rw [phredErrorProb, phredErrorProb, NNReal.coe_add, NNReal.coe_natCast,
      show -((Q : ℝ) + ((10 : ℝ≥0) : ℝ)) / 10 = -(Q : ℝ) / 10 + -1 by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_neg_one]
    ring
  · -- Item 3: `Q + 33 ≤ 126` is the code of a Unicode scalar value.
    have hv : (Q + 33).isValidChar := Or.inl (by omega)
    have hcode : (Char.ofNat (Q + 33)).toNat = Q + 33 := by simp [Char.toNat_ofNat, hv]
    have h33 : '!'.toNat = 33 := rfl
    have h126 : '~'.toNat = 126 := rfl
    refine ⟨hcode, ?_, ?_⟩ <;>
      rw [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat_val, Char.toNat_val] <;> omega
  · -- Item 4: `log₁₀` is strictly increasing.
    have := Real.logb_lt_logb h10 ha.1 hab
    rw [phredScore, phredScore]
    linarith

/-- **Probability that independent base calls are all correct** (Zhang et al. 2014, Section 2.1,
which takes the errors of base calls to be independent events). For finitely many base calls `i`
with scores `Qᵢ ≥ 0`, whose error events `Wᵢ`, measurable sets of a measure space, are independent
with probabilities `e(Qᵢ) = 10 ^ (-Qᵢ / 10)` (`ReadMixtureContamination.phredErrorProb`), the
probability that all calls are correct is `∏ᵢ (1 - e(Qᵢ))`, and if every `Qᵢ > 0`, its logarithm
is `∑ᵢ log (1 - 10 ^ (-Qᵢ / 10))`. A call of score `0` is wrong with probability `1`, so with such
a call the probability is `0`, whose logarithm is `-∞`.

The scores are real, as `phredErrorProb` takes them; for integer Phred scores, `Qᵢ > 0` means
`Qᵢ ≥ 1`. Independence of the events makes the measure a probability measure. Here `log` is
`Real.log`, `10 ^ x` is `Real.rpow`, and probabilities are `Measure.real`. -/
public theorem measureReal_iInter_compl_eq_prod_and_log_eq_sum {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {Q : ι → ℝ≥0} {W : ι → Set Ω}
    (hW : ∀ i, MeasurableSet (W i)) (hind : iIndepSet W μ)
    (hprob : ∀ i, μ.real (W i) = phredErrorProb (Q i)) :
    μ.real (⋂ i, (W i)ᶜ) = ∏ i, (1 - phredErrorProb (Q i)) ∧
      ((∀ i, 0 < Q i) →
        Real.log (μ.real (⋂ i, (W i)ᶜ)) = ∑ i, Real.log (1 - phredErrorProb (Q i))) := by
  have := hind.isProbabilityMeasure
  -- Independence gives the product of the probabilities of the complements.
  have hprod : μ.real (⋂ i, (W i)ᶜ) = ∏ i, (1 - phredErrorProb (Q i)) := by
    have hcompl : ∀ i, MeasurableSet[MeasurableSpace.generateFrom {W i}] (W i)ᶜ := fun i ↦
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
    rw [measureReal_def, ((iIndepSet_iff_iIndep _ _).1 hind).meas_iInter hcompl,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← measureReal_def, probReal_compl_eq_one_sub (hW i), hprob i]
  refine ⟨hprod, fun hQ ↦ ?_⟩
  -- A positive score has error probability `10 ^ (-Q / 10) < 1`, so each factor is positive.
  have hlt : ∀ i, phredErrorProb (Q i) < 1 := fun i ↦
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      have : (0 : ℝ) < Q i := NNReal.coe_pos.2 (hQ i)
      linarith)
  rw [hprod, Real.log_prod fun i _ ↦ (sub_pos.2 (hlt i)).ne']

end Domains.Biology.ComputationalBiology.PhredQuality
