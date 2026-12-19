/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.BayesOptimal
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-!
# A multiaccuracy correction decreases the squared distance to the Bayes predictor

Let `D` be a probability measure on `X × Bool`, a distribution of individuals `x` with binary
labels `y` (`false` read as `0` and `true` as `1`), and let `κ` be a Markov kernel that
disintegrates `D` (`D.IsCondKernel κ`, as `D.condKernel` does). The Bayes predictor is main's
`Cslib.MachineLearning.PACLearning.kernelTrueProb κ`, `p*(x) = κ(x)({true})`, a version of
`E[y | x]`. For a measurable predictor `p : X → [0, 1]` and a measurable auditor
`c : X → [-1, 1]` with `E[c(x) (y - p(x))] ≥ α ≥ 0`, the corrected predictor
`p' = Π_{[0,1]}(p + α c)`, where `Π_{[0,1]}` is the projection onto `[0, 1]`, satisfies
`E[(p' - p*)²] ≤ E[(p - p*)²] - α²`; and so does the predictor corrected on the level set
`{p = v}` alone, when `E[c(x) (y - v) 1[p(x) = v]] ≥ α`.

## Main results

* `integral_sq_sub_le_of_correction`: the two inequalities above.

## Implementation notes

Expectations are integrals over `X × Bool` with respect to `D`. Disintegrating `D` as
`D.fst ⊗ₘ κ` gives `E[g(x) y] = E[g(x) p*(x)]` for every bounded measurable `g`, so
`E[c(x) (y - p(x))] = E[c(x) (p*(x) - p(x))]`. Expanding the square gives
`E[(p + α c - p*)²] ≤ E[(p - p*)²] - 2 α² + α²`, and the projection onto `[0, 1]` moves no value
away from `p*(x) ∈ [0, 1]`. The level-set clause is the first one for the auditor `c 1[p = v]`.

Hébert-Johnson, Kim, Reingold and Rothblum carry out this computation in the proofs of their
Lemmas 3.2 and 3.6, for updates on subsets of a finite universe under the uniform distribution.
Kim, Ghorbani and Zou's convergence analysis of Multiaccuracy Boost (Appendix B.2, Lemma 6)
tracks the cross-entropy under multiplicative updates instead.

## References

* U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration: Calibration
  for the (Computationally-Identifiable) Masses*, ICML (2018); arXiv:1711.08513v2, titled
  *Calibration for the (Computationally-Identifiable) Masses* (the version read, numbering as
  there), Sections 1.2 and 2, the proofs of Lemmas 3.2 and 3.6.
* M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for Fairness in
  Classification*, AIES (2019); arXiv:1805.12317v2 (the version read), Appendix B.2.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open Cslib.MachineLearning.PACLearning

namespace Cslib.MachineLearning.MultiaccuracyCorrection

variable {X : Type*} [MeasurableSpace X]

-- The label is measurable.
private lemma measurable_label : Measurable (fun z : X × Bool => (z.2.toNat : ℝ)) :=
  (measurable_of_countable (fun b : Bool => (b.toNat : ℝ))).comp measurable_snd

omit [MeasurableSpace X] in
-- The label lies in `[0, 1]`.
private lemma label_mem_Icc (z : X × Bool) : (z.2.toNat : ℝ) ∈ Icc (0 : ℝ) 1 := by
  cases z.2 <;> simp

-- A function that is almost everywhere bounded is integrable for a finite measure.
private lemma integrable_of_ae_abs_le {D : Measure (X × Bool)} [IsFiniteMeasure D]
    {f : X × Bool → ℝ} (hf : AEStronglyMeasurable f D) (K : ℝ) (hK : ∀ᵐ z ∂D, |f z| ≤ K) :
    Integrable f D :=
  Integrable.of_bound hf K (hK.mono fun z hz => by rwa [Real.norm_eq_abs])

-- The integral of the label under a probability measure on `Bool` is the mass of `{true}`.
private lemma integral_label_bool (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ∫ b, (b.toNat : ℝ) ∂μ = (μ {true}).toReal := by
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def]

-- For a Markov kernel disintegrating `D`, a bounded measurable function of `x` pulls out of the
-- label: `E[g(x) y] = E[g(x) p*(x)]`.
private lemma integral_mul_label {D : Measure (X × Bool)} [IsProbabilityMeasure D]
    {κ : Kernel X Bool} [IsMarkovKernel κ] [D.IsCondKernel κ] {g : X → ℝ} (hg : Measurable g)
    {K : ℝ} (hgK : ∀ x, |g x| ≤ K) :
    ∫ z, g z.1 * (z.2.toNat : ℝ) ∂D = ∫ z, g z.1 * (kernelTrueProb κ z.1 : ℝ) ∂D := by
  have hQm : Measurable (fun x => (kernelTrueProb κ x : ℝ)) :=
    measurable_subtype_coe.comp (measurable_kernelTrueProb κ)
  have hD := Measure.disintegrate D κ
  have hgm : AEStronglyMeasurable (fun z : X × Bool => g z.1) D :=
    (hg.comp measurable_fst).aestronglyMeasurable
  have hgK' : ∀ᵐ z ∂D, ‖g z.1‖ ≤ K :=
    ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hgK z.1)
  have hint1 : Integrable (fun z : X × Bool => g z.1 * (z.2.toNat : ℝ)) (D.fst ⊗ₘ κ) := by
    rw [hD]
    exact (Integrable.of_mem_Icc 0 1 measurable_label.aemeasurable
      (ae_of_all _ label_mem_Icc)).bdd_mul hgm hgK'
  have hint2 : Integrable (fun z : X × Bool => g z.1 * (kernelTrueProb κ z.1 : ℝ))
      (D.fst ⊗ₘ κ) := by
    rw [hD]
    exact (Integrable.of_mem_Icc 0 1 (hQm.comp measurable_fst).aemeasurable
      (ae_of_all _ fun z => (kernelTrueProb κ z.1).2)).bdd_mul hgm hgK'
  rw [← hD, Measure.integral_compProd hint1, Measure.integral_compProd hint2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_const_mul, integral_label_bool, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  rfl

-- Projecting onto `[0, 1]` moves no value away from a point of `[0, 1]`.
private lemma sq_projIcc_sub_le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ((projIcc 0 1 zero_le_one t : ℝ) - q) ^ 2 ≤ (t - q) ^ 2 := by
  rw [coe_projIcc]
  obtain ⟨h0, h1⟩ := hq
  rcases le_total t 0 with ht | ht
  · rw [min_eq_right (by linarith), max_eq_left ht]
    nlinarith
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht]
    · rw [min_eq_left ht1, max_eq_right zero_le_one]
      nlinarith

/-- For a finite measure, `(f - q) ^ 2` is integrable if `f` and `q` are a.e. strongly measurable
and take values in `[0, 1]` a.e. -/
private lemma integrable_sq_sub_of_mem_Icc {D : Measure (X × Bool)} [IsFiniteMeasure D]
    {f q : X × Bool → ℝ} (hf : AEStronglyMeasurable f D) (hq : AEStronglyMeasurable q D)
    (hf01 : ∀ᵐ z ∂D, f z ∈ Icc (0 : ℝ) 1) (hq01 : ∀ᵐ z ∂D, q z ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z => (f z - q z) ^ 2) D := by
  refine integrable_of_ae_abs_le ((hf.sub hq).pow 2) 1 ?_
  filter_upwards [hf01, hq01] with z hfz hqz
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [hfz.1, hfz.2, hqz.1, hqz.2]

-- The first clause of the theorem, for any measurable auditor with values in `[-1, 1]`.
private lemma correction_le {D : Measure (X × Bool)} [IsProbabilityMeasure D] {pstar : X → ℝ}
    (hQmeas : Measurable pstar) (hQ01' : ∀ x, pstar x ∈ Icc (0 : ℝ) 1)
    (hlabel : ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ z, g z.1 * (z.2.toNat : ℝ) ∂D = ∫ z, g z.1 * pstar z.1 ∂D)
    {p c : X → ℝ} (hpm : Measurable p)
    (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1) (hcm : Measurable c) (hc : ∀ x, c x ∈ Icc (-1 : ℝ) 1)
    {α : ℝ} (hα : 0 ≤ α) (hcorr : α ≤ ∫ z, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D) :
    ∫ z, ((projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) - pstar z.1) ^ 2 ∂D ≤
      ∫ z, (p z.1 - pstar z.1) ^ 2 ∂D - α ^ 2 := by
  have hQ01 : ∀ᵐ z ∂D, pstar z.1 ∈ Icc (0 : ℝ) 1 := ae_of_all _ fun z => hQ01' z.1
  have hQm : AEStronglyMeasurable (fun z : X × Bool => pstar z.1) D :=
    (hQmeas.comp measurable_fst).aestronglyMeasurable
  have hPm : Measurable (fun z : X × Bool => p z.1) := hpm.comp measurable_fst
  have hCm : Measurable (fun z : X × Bool => c z.1) := hcm.comp measurable_fst
  have hP01 : ∀ᵐ z ∂D, p z.1 ∈ Icc (0 : ℝ) 1 := ae_of_all _ fun z => hp z.1
  have hCK : ∀ᵐ z ∂D, ‖c z.1‖ ≤ 1 :=
    ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (abs_le.2 (hc z.1))
  -- Integrability of the terms.
  have hCY : Integrable (fun z : X × Bool => c z.1 * (z.2.toNat : ℝ)) D :=
    (Integrable.of_mem_Icc 0 1 measurable_label.aemeasurable
      (ae_of_all _ label_mem_Icc)).bdd_mul hCm.aestronglyMeasurable hCK
  have hCP : Integrable (fun z : X × Bool => c z.1 * p z.1) D :=
    (Integrable.of_mem_Icc 0 1 hPm.aemeasurable hP01).bdd_mul hCm.aestronglyMeasurable hCK
  have hCQ : Integrable (fun z : X × Bool => c z.1 * pstar z.1) D :=
    (Integrable.of_mem_Icc 0 1 hQm.aemeasurable hQ01).bdd_mul hCm.aestronglyMeasurable hCK
  -- The residual against `p*`: `E[c (p - p*)] ≤ -α`.
  have hY := hlabel c hcm (fun x => abs_le.2 (hc x))
  have hkey : ∫ z, c z.1 * (p z.1 - pstar z.1) ∂D ≤ -α := by
    have e1 : ∫ z, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D =
        ∫ z, c z.1 * (z.2.toNat : ℝ) ∂D - ∫ z, c z.1 * p z.1 ∂D := by
      rw [← integral_sub hCY hCP]
      congr 1
      ext z
      ring
    have e2 : ∫ z, c z.1 * (p z.1 - pstar z.1) ∂D =
        ∫ z, c z.1 * p z.1 ∂D - ∫ z, c z.1 * pstar z.1 ∂D := by
      rw [← integral_sub hCP hCQ]
      congr 1
      ext z
      ring
    linarith
  -- The pointwise bound.
  have hpt : ∀ᵐ z ∂D, ((projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) - pstar z.1) ^ 2 ≤
      (p z.1 - pstar z.1) ^ 2 + 2 * α * (c z.1 * (p z.1 - pstar z.1)) + α ^ 2 := by
    filter_upwards [hQ01] with z hz
    have h1 := sq_projIcc_sub_le hz (p z.1 + α * c z.1)
    obtain ⟨hc0, hc1⟩ := hc z.1
    have hc2 : c z.1 ^ 2 ≤ 1 := by nlinarith
    have hα2 : α ^ 2 * c z.1 ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg α]
    nlinarith
  -- Integrate.
  have hPQ : Integrable (fun z : X × Bool => (p z.1 - pstar z.1) ^ 2) D :=
    integrable_sq_sub_of_mem_Icc hPm.aestronglyMeasurable hQm hP01 hQ01
  have hCPQ : Integrable (fun z : X × Bool => c z.1 * (p z.1 - pstar z.1)) D := by
    have := hCP.sub hCQ
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  have hlhs : Integrable
      (fun z : X × Bool => ((projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) - pstar z.1) ^ 2)
      D := by
    have hproj : Measurable
        (fun z : X × Bool => (projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ)) :=
      (continuous_subtype_val.comp continuous_projIcc).measurable.comp
        (hPm.add (hCm.const_mul α))
    exact integrable_sq_sub_of_mem_Icc hproj.aestronglyMeasurable hQm
      (ae_of_all _ fun z => (projIcc 0 1 zero_le_one (p z.1 + α * c z.1)).2) hQ01
  have hrhs : Integrable (fun z : X × Bool =>
      (p z.1 - pstar z.1) ^ 2 + 2 * α * (c z.1 * (p z.1 - pstar z.1)) + α ^ 2) D :=
    (hPQ.add (hCPQ.const_mul (2 * α))).add (integrable_const _)
  calc ∫ z, ((projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) - pstar z.1) ^ 2 ∂D
      ≤ ∫ z, ((p z.1 - pstar z.1) ^ 2 + 2 * α * (c z.1 * (p z.1 - pstar z.1)) + α ^ 2) ∂D :=
        integral_mono_ae hlhs hrhs hpt
    _ = ∫ z, (p z.1 - pstar z.1) ^ 2 ∂D +
          2 * α * ∫ z, c z.1 * (p z.1 - pstar z.1) ∂D + α ^ 2 := by
        have h1 := integral_add (hPQ.add (hCPQ.const_mul (2 * α)))
          (integrable_const (μ := D) (α ^ 2))
        have h2 := integral_add hPQ (hCPQ.const_mul (2 * α))
        simp only [Pi.add_apply] at h1 h2
        rw [h1, h2, integral_const_mul, integral_const]
        simp
    _ ≤ ∫ z, (p z.1 - pstar z.1) ^ 2 ∂D - α ^ 2 := by nlinarith

/-- **Each multiaccuracy correction decreases the squared distance to the Bayes predictor.** Let
`D` be a probability measure on `X × Bool`, with the label `y` of `(x, y)` read as `0` for
`false` and `1` for `true`, let `κ` be a Markov kernel from `X` to `Bool` with
`D.fst ⊗ₘ κ = D`, and write `p*(x)` for `kernelTrueProb κ x`, the mass `κ(x)({true})`. Let
`p, c : X → ℝ` be measurable with `p x ∈ [0, 1]` and `c x ∈ [-1, 1]` for all `x`, and let
`α ≥ 0`. Write `Π` for the projection of `ℝ` onto `[0, 1]` (`Set.projIcc 0 1`). Then:

1. if `α ≤ ∫ c(x) (y - p(x)) dD`, then
   `∫ (Π(p(x) + α c(x)) - p*(x))² dD ≤ ∫ (p(x) - p*(x))² dD - α²`;
2. for every `v : ℝ`, if `α ≤ ∫ c(x) (y - v) 1[p(x) = v] dD`, where `1[p(x) = v]` is `1` if
   `p(x) = v` and `0` otherwise, then the predictor `p'` equal to `Π(p(x) + α c(x))` where
   `p(x) = v` and to `p(x)` elsewhere satisfies
   `∫ (p'(x) - p*(x))² dD ≤ ∫ (p(x) - p*(x))² dD - α²`.

Source: U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, ICML (2018),
arXiv:1711.08513v2 (the version read): the proof of Lemma 3.2, for updates of a predictor on a
set `S` by a step `δ_S`, and the proof of Lemma 3.6, for updates on the sets
`S_v = {i : xᵢ ∈ λ(v)} ∩ S` of a discretized predictor, bound below the decrease of `‖p* - x‖²`
under the projected update, stated there for a finite universe of `N` individuals sampled
uniformly, with outcomes Bernoulli with parameters `p*ᵢ` and steps computed from statistical
queries (Lemma 3.2) or guess-and-check queries (Lemma 3.6). Derived here for any probability
measure `D` with a disintegrating kernel, any auditor `c` with values in `[-1, 1]`, the step `α`,
the hypotheses `α ≤ ∫ c(x) (y - p(x)) dD` and `α ≤ ∫ c(x) (y - v) 1[p(x) = v] dD`, and the
decrease `α²`. -/
theorem integral_sq_sub_le_of_correction (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (κ : Kernel X Bool) [IsMarkovKernel κ] [D.IsCondKernel κ] {p c : X → ℝ}
    (hpm : Measurable p) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1) (hcm : Measurable c)
    (hc : ∀ x, c x ∈ Icc (-1 : ℝ) 1) {α : ℝ} (hα : 0 ≤ α) :
    (α ≤ ∫ z, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D →
      ∫ z, ((projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) - kernelTrueProb κ z.1) ^ 2 ∂D ≤
        ∫ z, (p z.1 - kernelTrueProb κ z.1) ^ 2 ∂D - α ^ 2) ∧
    (∀ v : ℝ, α ≤ ∫ z, (if p z.1 = v then c z.1 * ((z.2.toNat : ℝ) - v) else 0) ∂D →
      ∫ z, ((if p z.1 = v then (projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) else p z.1) -
          kernelTrueProb κ z.1) ^ 2 ∂D ≤
        ∫ z, (p z.1 - kernelTrueProb κ z.1) ^ 2 ∂D - α ^ 2) := by
  have hQmeas : Measurable (fun x => (kernelTrueProb κ x : ℝ)) :=
    measurable_subtype_coe.comp (measurable_kernelTrueProb κ)
  have hlabel : ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ z, g z.1 * (z.2.toNat : ℝ) ∂D = ∫ z, g z.1 * (kernelTrueProb κ z.1 : ℝ) ∂D :=
    fun g hg hgK => integral_mul_label hg hgK
  have hQ01 : ∀ x, (kernelTrueProb κ x : ℝ) ∈ Icc (0 : ℝ) 1 := fun x => (kernelTrueProb κ x).2
  refine ⟨correction_le hQmeas hQ01 hlabel hpm hp hcm hc hα, fun v hv => ?_⟩
  -- The auditor `c 1[p = v]`.
  set cS : X → ℝ := fun x => if p x = v then c x else 0 with hcS_def
  have hcSm : Measurable cS :=
    Measurable.ite (hpm (measurableSet_singleton v)) hcm measurable_const
  have hcS : ∀ x, cS x ∈ Icc (-1 : ℝ) 1 := by
    intro x
    by_cases h : p x = v
    · simpa [cS, h] using hc x
    · simp [cS, h]
  have hres : ∫ z, cS z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D =
      ∫ z, (if p z.1 = v then c z.1 * ((z.2.toNat : ℝ) - v) else 0) ∂D := by
    congr 1
    ext z
    by_cases h : p z.1 = v <;> simp [cS, h]
  have hmain := correction_le hQmeas hQ01 hlabel hpm hp hcSm hcS hα (hres ▸ hv)
  have hpt : ∀ z : X × Bool,
      ((projIcc 0 1 zero_le_one (p z.1 + α * cS z.1) : ℝ) - kernelTrueProb κ z.1) ^ 2 =
        ((if p z.1 = v then (projIcc 0 1 zero_le_one (p z.1 + α * c z.1) : ℝ) else p z.1) -
          kernelTrueProb κ z.1) ^ 2 := by
    intro z
    by_cases h : p z.1 = v
    · simp [cS, h]
    · simp only [cS, h, ite_false, mul_zero, add_zero]
      rw [coe_projIcc, min_eq_right (hp z.1).2, max_eq_right (hp z.1).1]
  simpa only [hpt] using hmain

end Cslib.MachineLearning.MultiaccuracyCorrection
