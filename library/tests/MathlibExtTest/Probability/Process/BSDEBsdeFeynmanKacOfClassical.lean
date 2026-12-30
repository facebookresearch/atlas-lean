/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BSDEBsdeFeynmanKacOfClassical
import MathlibExt.Probability.ItoFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Tests for the nonlinear Feynman–Kac formula

* The forward process is Brownian motion, `u(t, y) = sin y`, and the generator
  `y / 2 + |z| - |cos x|` is nonlinear and depends on all three arguments. The second space
  derivative and the dependence on `Z` both enter the equation for `u`.
* The forward process is any solution of `dX = c dt + dB` started at `x`, and
  `u(t, y) = y + arctan t`. The time derivative and the drift both enter the equation for `u`, and
  the solution depends on time.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open MathlibExt.Probability.BSDEWanted
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Process.BSDEBsdeFeynmanKacOfClassical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}

/-- Brownian motion is adapted to its augmented filtration. -/
private theorem adapted_brownian (hF : IsAugmentedBrownianFiltration P F B) : Adapted F B := by
  intro t
  rw [hF t]
  exact (comap_measurable (B t)).mono (le_sup_of_le_left (le_iSup₂_of_le t le_rfl le_rfl)) le_rfl

/-- A Brownian path with continuous sample paths is jointly measurable. -/
private theorem measurable_brownian (hF : IsAugmentedBrownianFiltration P F B)
    (hBcont : ∀ ω, Continuous fun t ↦ B t ω) : Measurable fun p : ℝ≥0 × Ω ↦ B p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := B) hBcont
    fun t ↦ (adapted_brownian hF t).mono (F.le t) le_rfl

/-- Brownian motion has finite energy on every bounded time interval. -/
private theorem energy_brownian [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (hBcont : ∀ ω, Continuous fun t ↦ B t ω)
    (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖B u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  have hm : Measurable fun p : Ω × ℝ ↦ ‖B p.2.toNNReal p.1‖ₑ ^ 2 :=
    ((measurable_brownian hF hBcont).comp
      (measurable_snd.real_toNNReal.prodMk measurable_fst)).eNorm.pow_const 2
  have hsq : ∀ s : ℝ≥0, ∫⁻ ω, ‖B s ω‖ₑ ^ 2 ∂P = s := fun s ↦ by
    have hL : MemLp (B s) 2 P :=
      (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    have h := hB.toIsPreBrownianReal.integral_sub_sq (zero_le (a := s))
    have h0 : ∫ ω, B s ω ^ 2 ∂P = s := by
      rw [← sub_zero (s : ℝ), ← NNReal.coe_zero, ← h]
      refine integral_congr_ae ?_
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      simp [hω]
    have h1 : ∀ ω, ‖B s ω‖ₑ ^ 2 = ENNReal.ofReal (B s ω ^ 2) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _), h0, ENNReal.ofReal_coe_nnreal]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [hsq]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ioc (0 : ℝ) t, (t : ℝ≥0∞))
    (by simp [ENNReal.mul_eq_top]) (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_)
  exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)

/-- For the terminal value `sin (B_T)` and the generator `y / 2 + |z| - |cos (B_t)|`, the first
component of every solution is `sin (B_t)`. -/
example [IsProbabilityMeasure P] (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {T : ℝ≥0} {Y Z : ℝ≥0 → Ω → ℝ}
    (hYZ : IsBSDESolution P F B T (fun t ω y z ↦ y / 2 + |z| - |Real.cos (B t ω)|)
      (fun ω ↦ Real.sin (B T ω)) Y Z) :
    ∀ t ≤ T, ∀ᵐ ω ∂P, Y t ω = Real.sin (B t ω) := by
  have hBF := adapted_brownian hF
  have hsin : LipschitzWith 1 Real.sin := Real.lipschitzWith_sin
  have hd : deriv Real.sin = Real.cos := Real.deriv_sin
  refine bsde_feynmanKac_of_classical (K := 1) (b := fun _ ↦ 0) (σ := fun _ ↦ 1) (x := 0) (μ := 1)
    (f := fun x y z ↦ y / 2 + |z| - |Real.cos x|) (u := fun _ y ↦ Real.sin y) hB hBcont hF
    ((LipschitzWith.const _).weaken zero_le_one) ((LipschitzWith.const _).weaken zero_le_one) hsin
    ?_ hBF hBcont (energy_brownian hB hF hBcont) ?_ (Real.contDiff_sin.comp contDiff_snd)
    ⟨1, fun _ y ↦ ?_⟩ ⟨1, fun _ y ↦ ?_⟩ ?_ (fun _ ↦ rfl) hYZ
  · intro x x' y y' z z'
    have h1 : |(|z| - |z'|)| ≤ |z - z'| := abs_abs_sub_abs_le_abs_sub z z'
    have h2 : |(|Real.cos x| - |Real.cos x'|)| ≤ |x - x'| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x x')
    have h3 : |(y - y') / 2| ≤ |y - y'| := by
      rw [abs_div, abs_two]
      linarith [abs_nonneg (y - y')]
    calc |y / 2 + |z| - |Real.cos x| - (y' / 2 + |z'| - |Real.cos x'|)|
        = |(y - y') / 2 + (|z| - |z'|) - (|Real.cos x| - |Real.cos x'|)| := by ring_nf
      _ ≤ |(y - y') / 2| + |(|z| - |z'|)| + |(|Real.cos x| - |Real.cos x'|)| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 1 * (|x - x'| + |y - y'| + |z - z'|) := by linarith
  · intro t
    have h := ito_formula hB hBF hInd (measurable_brownian hF hBcont) (f := fun x ↦ x) contDiff_id 1
      (by simp) (by simp) t
    filter_upwards [h, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2
    simpa [h2] using h1
  · simpa [hd] using Real.abs_cos_le_one y
  · exact (Real.abs_sin_le_one y).trans (by linarith [abs_nonneg y])
  · intro t _ y
    simp [hd]
    ring

/-- For a solution `X` of `dX = c dt + dB` started at `x` and the generator
`-c z - cos² (y - X_t)`, with terminal value `X_T + arctan T`, the first component of every
solution is `X_t + arctan t`. -/
example [IsProbabilityMeasure P] (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B) (c x : ℝ) {X : ℝ≥0 → Ω → ℝ} (hXF : Adapted F X)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hX2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hX : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = x + itoIntegral P F B (fun _ _ ↦ 1) t ω +
      ∫ _u in (0 : ℝ)..t, c) {T : ℝ≥0} {Y Z : ℝ≥0 → Ω → ℝ}
    (hYZ : IsBSDESolution P F B T (fun t ω y z ↦ -c * z - Real.cos (y - X t ω) ^ 2)
      (fun ω ↦ X T ω + Real.arctan T) Y Z) :
    ∀ t ≤ T, ∀ᵐ ω ∂P, Y t ω = X t ω + Real.arctan t := by
  have hcos : ∀ v w : ℝ, |Real.cos v ^ 2 - Real.cos w ^ 2| ≤ 2 * |v - w| := fun v w ↦ by
    have h1 : |Real.cos v - Real.cos w| ≤ |v - w| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul v w
    have h2 : |Real.cos v + Real.cos w| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one v, Real.abs_cos_le_one w])
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) zero_le_two
  have hd : ∀ t y : ℝ, HasDerivAt (fun y ↦ y + Real.arctan t) 1 y :=
    fun t y ↦ (hasDerivAt_id y).add_const _
  have hd' : ∀ t : ℝ, deriv (fun y ↦ y + Real.arctan t) = fun _ ↦ 1 :=
    fun t ↦ funext fun y ↦ (hd t y).deriv
  refine bsde_feynmanKac_of_classical (K := 1) (b := fun _ ↦ c) (σ := fun _ ↦ 1) (x := x)
    (μ := |c| + 2) (f := fun x y z ↦ -c * z - Real.cos (y - x) ^ 2)
    (φ := fun y ↦ y + Real.arctan T) (u := fun t y ↦ y + Real.arctan t) hB hBcont hF
    ((LipschitzWith.const _).weaken zero_le_one) ((LipschitzWith.const _).weaken zero_le_one)
    (LipschitzWith.of_dist_le_mul fun y y' ↦ by simp) ?_ hXF hXcont hX2 hX
    (contDiff_snd.add (Real.contDiff_arctan.comp contDiff_fst))
    ⟨1, fun t y ↦ by simp⟩ ⟨2, fun t y ↦ ?_⟩ ?_ (fun _ ↦ rfl) hYZ
  · intro x x' y y' z z'
    have h1 := hcos (y - x) (y' - x')
    have h2 : |y - x - (y' - x')| ≤ |x - x'| + |y - y'| := by
      rw [show y - x - (y' - x') = (y - y') - (x - x') by ring]
      linarith [abs_sub (y - y') (x - x')]
    have h3 : 0 ≤ |c| * (|x - x'| + |y - y'|) := by positivity
    calc |-c * z - Real.cos (y - x) ^ 2 - (-c * z' - Real.cos (y' - x') ^ 2)|
        = |-(c * (z - z')) - (Real.cos (y - x) ^ 2 - Real.cos (y' - x') ^ 2)| := by ring_nf
      _ ≤ |c| * |z - z'| + 2 * |y - x - (y' - x')| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul]
        gcongr
      _ ≤ (|c| + 2) * (|x - x'| + |y - y'| + |z - z'|) := by
        nlinarith [abs_nonneg (z - z')]
  · have h1 : |Real.arctan t| ≤ 2 := abs_le.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
    linarith [abs_add_le y (Real.arctan t), abs_nonneg y]
  · intro t _ y
    have h1 : deriv (fun s : ℝ ↦ y + Real.arctan s) t = 1 / (1 + t ^ 2) :=
      ((Real.hasDerivAt_arctan t).const_add y).deriv
    simp only [hd', deriv_const, h1, add_sub_cancel_left, Real.cos_sq_arctan]
    ring

end MathlibExtTest.Probability.Process.BSDEBsdeFeynmanKacOfClassical
