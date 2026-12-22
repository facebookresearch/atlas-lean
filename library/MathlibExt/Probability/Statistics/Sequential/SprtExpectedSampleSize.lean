/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WaldInequalities
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Expected sample size of Wald's sequential probability ratio test

`wald_equation_infinitePi` allows the test never to stop on a null set. Replacing infinity
by zero before testing the stopping-time property need not preserve that property. Instead
we keep the original continuation events throughout the tail-sum argument.

`sprt_expectedSampleSize_klDiv` applies this identity under both laws, with an exact
specialisation when the stopped statistic lands on a boundary without overshoot.

## References

- A. Wald, "Sequential tests of statistical hypotheses," *Annals of Mathematical Statistics*
  16(2) (1945), 117–186, §3. <https://doi.org/10.1214/aoms/1177731118>
- D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer, 1985,
  Ch. II, §2. <https://doi.org/10.1007/978-1-4757-1862-1>
- R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal decision
  making: a formal analysis of models of performance in two-alternative forced-choice tasks,"
  *Psychological Review* 113(4) (2006), 700–765, Appendix A, Eqs. (A10)–(A11) (the
  zero-overshoot approximations). <https://doi.org/10.1037/0033-295X.113.4.700>
-/

public section

open ProbabilityTheory InformationTheory Finset
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

private theorem ae_exists_stop_of_finite_mean {μ : Measure (ℕ → X)}
    {T : (ℕ → X) → WithTop ℕ} (hT : IsStoppingTime (observationFiltration X) T)
    (hfin : (∫⁻ ω, ((show ℕ∞ from T ω) : ℝ≥0∞) ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, (n : WithTop ℕ) = T ω := by
  have hm : Measurable fun ω => ((show ℕ∞ from T ω) : ℝ≥0∞) :=
    (measurable_of_countable (fun n : WithTop ℕ => ((show ℕ∞ from n) : ℝ≥0∞))).comp
      (hT.measurable.mono hT.measurableSpace_le le_rfl)
  filter_upwards [ae_lt_top hm hfin] with ω hω
  exact WithTop.ne_top_iff_exists.mp (ENat.toENNReal_ne_top.mp hω.ne)

/-- **Wald's equation on i.i.d. paths.** For a stopping time of finite mean in the filtration
of the first `n` observations with common law `P`, the expectation of the sum of an integrable
function `g` over the observations taken equals the mean sample size times the mean of `g`.
The stopping time may be infinite on a null set; its mean counts infinity as infinity before
conversion to `ℝ`. -/
theorem wald_equation_infinitePi (P : Measure X) [IsProbabilityMeasure P]
    {g : X → ℝ} (hg : Integrable g P) {T : (ℕ → X) → WithTop ℕ}
    (hT : IsStoppingTime (observationFiltration X) T)
    (hfin : (∫⁻ ω, ((show ℕ∞ from T ω) : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P)) ≠ ∞) :
    ∫ ω, stoppedValue (fun n ω => ∑ i ∈ range n, g (ω i)) T ω
        ∂Measure.infinitePi (fun _ : ℕ => P) =
      (∫⁻ ω, ((show ℕ∞ from T ω) : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P)).toReal *
        ∫ x, g x ∂P := by
  let μ := Measure.infinitePi fun _ : ℕ => P
  let A (i : ℕ) := {ω | (i : WithTop ℕ) < T ω}
  have hA (i : ℕ) : MeasurableSet (A i) :=
    (observationFiltration X).le i _ (hT.measurableSet_gt i)
  have htail := lintegral_enat_eq_tsum μ (T := T) hA
  have heval (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hfactor (f : X → ℝ) (hf : Integrable f P) (i : ℕ) :
      ∫ ω, (A i).indicator (fun ω => f (ω i)) ω ∂μ = μ.real (A i) * ∫ x, f x ∂P := by
    rw [integral_indicator (hA i)]
    refine ((indep_observationFiltration_comap_eval P i).setIntegral_eq_mul
      ((observationFiltration X).le i) (f := f) (heval i).measurable.aemeasurable
      (hT.measurableSet_gt i) ?_).trans ?_
    · rw [(heval i).map_eq]
      exact hf.aestronglyMeasurable
    · exact congrArg (μ.real (A i) * ·) ((heval i).hasLaw.integral_comp hf.aestronglyMeasurable)
  let F (i : ℕ) := (A i).indicator fun ω => g (ω i)
  have hF (i : ℕ) : Integrable (F i) μ :=
    (((heval i).integrable_comp hg.aestronglyMeasurable).mpr hg).indicator (hA i)
  have hsum : Summable fun i => ∫ ω, ‖F i ω‖ ∂μ := by
    have hs : Summable fun i => μ.real (A i) :=
      ENNReal.summable_toReal (htail ▸ hfin : (∑' i, μ (A i)) ≠ ∞)
    refine (hs.mul_right (∫ x, ‖g x‖ ∂P)).congr fun i => ?_
    simp only [F, norm_indicator_eq_indicator_norm]
    exact (hfactor _ hg.norm i).symm
  have heq : stoppedValue (fun n ω => ∑ i ∈ range n, g (ω i)) T =ᵐ[μ]
      fun ω => ∑' i, F i ω := by
    filter_upwards [ae_exists_stop_of_finite_mean hT hfin] with ω hω
    obtain ⟨n, hn⟩ := hω
    rw [stoppedValue, ← hn, show (n : WithTop ℕ).untopA = n from rfl]
    simpa [← hn, F, A, Set.indicator_apply] using
      sum_eq_tsum_indicator (fun i => g (ω i)) (range n)
  rw [integral_congr_ae heq, ← integral_tsum_of_summable_integral_norm hF hsum,
    htail, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ← tsum_mul_right]
  exact tsum_congr (hfactor g hg)

private theorem integral_stoppedValue_of_two_values {μ : Measure (ℕ → X)} [IsProbabilityMeasure μ]
    {T : (ℕ → X) → WithTop ℕ} (hT : IsStoppingTime (observationFiltration X) T)
    (hfin : (∫⁻ ω, ((show ℕ∞ from T ω) : ℝ≥0∞) ∂μ) ≠ ∞)
    {L : ℕ → (ℕ → X) → ℝ} (hL : Adapted (observationFiltration X) L)
    {c d : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hc : c ∈ s) (hd : d ∉ s)
    (hhit : ∀ᵐ ω ∂μ, stoppedValue L T ω = c ∨ stoppedValue L T ω = d) :
    let p := μ.real {ω | ∃ n : ℕ, T ω = n ∧ L n ω ∈ s}
    ∫ ω, stoppedValue L T ω ∂μ = (1 - p) * d + p * c := by
  classical
  let A := {ω | ∃ n : ℕ, T ω = n ∧ L n ω ∈ s}
  have hA : MeasurableSet A := by
    unfold A
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => (observationFiltration X).le n _
      ((hT.measurableSet_eq n).inter (hL n hs))
  have heq : stoppedValue L T =ᵐ[μ] A.piecewise (fun _ => c) (fun _ => d) := by
    filter_upwards [ae_exists_stop_of_finite_mean hT hfin, hhit] with ω hω h
    obtain ⟨n, hn⟩ := hω
    have hmem : ω ∈ A ↔ stoppedValue L T ω ∈ s := by
      rw [stoppedValue, ← hn, show (n : WithTop ℕ).untopA = n from rfl]
      simp [A, ← hn]
    rcases h with h | h
    · rw [Set.piecewise_eq_of_mem _ _ _ (hmem.mpr (h.symm ▸ hc)), h]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (mt hmem.mp (h.symm ▸ hd)), h]
  rw [integral_congr_ae heq, integral_piecewise hA (integrableOn_const) (integrableOn_const),
    setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hA, smul_eq_mul, smul_eq_mul,
    add_comm]

/-- **Expected sample size of the SPRT.** Let `P₀ ≠ P₁` be mutually absolutely continuous
probability laws with log-likelihood ratio integrable under both. For log-boundaries `a < 0 < b`
and finite mean stopping times under both product laws, each mean equals the mean stopped
log-likelihood ratio divided by the KL divergence, reversing the sign and the order of the
laws under `P₀`. Both divergences are finite and strictly positive.

If the statistic hits `a` or `b` exactly almost surely under each law, the zero-overshoot
formulas in terms of the false positive probability `α` and false negative probability `β`
are equalities. No approximation error bound is asserted for nonzero overshoot. -/
theorem sprt_expectedSampleSize_klDiv {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hne : P₀ ≠ P₁)
    (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁) (h₁ : Integrable (llr P₁ P₀) P₁)
    (h₀ : Integrable (llr P₁ P₀) P₀) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hN₁ : (∫⁻ ω, ((show ℕ∞ from sprtTime P₀ P₁ h₁₀ h₀₁ a b ω) : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => P₁)) ≠ ∞)
    (hN₀ : (∫⁻ ω, ((show ℕ∞ from sprtTime P₀ P₁ h₁₀ h₀₁ a b ω) : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => P₀)) ≠ ∞) :
    let μ₁ := Measure.infinitePi fun _ : ℕ => P₁
    let μ₀ := Measure.infinitePi fun _ : ℕ => P₀
    let N := sprtTime P₀ P₁ h₁₀ h₀₁ a b
    let S := stoppedValue (llrSum P₀ P₁ h₁₀ h₀₁) N
    let E₁ := (∫⁻ ω, ((show ℕ∞ from N ω) : ℝ≥0∞) ∂μ₁).toReal
    let E₀ := (∫⁻ ω, ((show ℕ∞ from N ω) : ℝ≥0∞) ∂μ₀).toReal
    let D₁ := (klDiv P₁ P₀).toReal
    let D₀ := (klDiv P₀ P₁).toReal
    let α := μ₀.real (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b)
    let β := μ₁.real (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)
    0 < D₁ ∧ D₁ = (∫ x, llr P₁ P₀ x ∂P₁) ∧
    0 < D₀ ∧ D₀ = -(∫ x, llr P₁ P₀ x ∂P₀) ∧
    E₁ = (∫ ω, S ω ∂μ₁) / D₁ ∧ E₀ = -(∫ ω, S ω ∂μ₀) / D₀ ∧
    ((∀ᵐ ω ∂μ₁, S ω = a ∨ S ω = b) → (∀ᵐ ω ∂μ₀, S ω = a ∨ S ω = b) →
      E₁ = ((1 - β) * b + β * a) / D₁ ∧ E₀ = (-(1 - α) * a - α * b) / D₀) := by
  intro μ₁ μ₀ N S E₁ E₀ D₁ D₀ α β
  have hrev : llr P₀ P₁ =ᵐ[P₀] -llr P₁ P₀ := by
    filter_upwards [neg_llr h₀₁] with x hx using neg_eq_iff_eq_neg.mp hx
  have hD₁ : 0 < D₁ := ENNReal.toReal_pos (mt klDiv_eq_zero_iff.mp hne.symm)
    (klDiv_ne_top h₁₀ h₁)
  have hD₀ : 0 < D₀ := ENNReal.toReal_pos (mt klDiv_eq_zero_iff.mp hne)
    (klDiv_ne_top h₀₁ (h₀.neg.congr hrev.symm))
  have hmean₁ : D₁ = ∫ x, llr P₁ P₀ x ∂P₁ := toReal_klDiv_of_measure_eq h₁₀ (by simp)
  have hmean₀ : D₀ = -(∫ x, llr P₁ P₀ x ∂P₀) := by
    exact (toReal_klDiv_of_measure_eq h₀₁ (by simp)).trans
      ((integral_congr_ae hrev).trans (integral_neg' _))
  have hN := isStoppingTime_sprtTime P₀ P₁ h₁₀ h₀₁ a b
  have hE₁ : E₁ = (∫ ω, S ω ∂μ₁) / D₁ := by
    rw [eq_div_iff hD₁.ne', hmean₁]
    exact (wald_equation_infinitePi P₁ h₁ hN hN₁).symm
  have hE₀ : E₀ = -(∫ ω, S ω ∂μ₀) / D₀ := by
    rw [eq_div_iff hD₀.ne', hmean₀, mul_neg]
    exact congrArg Neg.neg (wald_equation_infinitePi P₀ h₀ hN hN₀).symm
  refine ⟨hD₁, hmean₁, hD₀, hmean₀, hE₁, hE₀, ?_⟩
  intro hhit₁ hhit₀
  have hL := adapted_llrSum P₀ P₁ h₁₀ h₀₁
  have hab := ha.trans hb
  have hs₁ : ∫ ω, S ω ∂μ₁ = (1 - β) * b + β * a :=
    integral_stoppedValue_of_two_values hN hN₁ hL measurableSet_Iic le_rfl
      (not_le.mpr hab) hhit₁
  have hs₀ : ∫ ω, S ω ∂μ₀ = (1 - α) * a + α * b :=
    integral_stoppedValue_of_two_values hN hN₀ hL measurableSet_Ici le_rfl
      (not_le.mpr hab) (hhit₀.mono fun _ h => h.symm)
  rw [hE₁, hE₀, hs₁, hs₀]
  refine ⟨rfl, ?_⟩
  congr 1
  ring

end MeasureTheory
