/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIS
public import MathlibExt.Probability.OrnsteinUhlenbeck
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The scalar SIS model with fluctuations in its contact rate

We distinguish white-noise interpretations by their Wong–Zakai drift correction.
The density formulas are on the open interval, not boundary point masses.

Source: K. Mamis and M. Farazmand, *Modeling correlated uncertainties in stochastic
compartmental models*, <https://doi.org/10.1016/j.mbs.2024.109226>, §§2–3 and Appendix A;
open version <https://arxiv.org/abs/2307.06866v1>.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.NoisyContactSIS

/-- The two interpretations of multiplicative white noise.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, Appendix A, (A2). -/
inductive Interpretation where
  | ito
  | stratonovich
  deriving DecidableEq

/-- The multiplier `ϖ` of the correction: zero for Itô and one for Stratonovich.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, Appendix A, (A2). -/
noncomputable def Interpretation.weight : Interpretation → ℝ
  | .ito => 0
  | .stratonovich => 1

/-- The deterministic SIS drift of the infected fraction at mean contact rate `lam`
and recovery rate `gamma`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equations (12)–(13). -/
noncomputable def drift (lam gamma x : ℝ) : ℝ := lam * x * (1 - x) - gamma * x

/-- The amplitude of the random fluctuation in the infected-fraction equation.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (13). -/
noncomputable def amplitude (sigma x : ℝ) : ℝ := sigma * x * (1 - x)

/-- The white-noise drift in the forward equation, with the interpretation correction.
Its variance coefficient is `amplitude sigma x ^ 2`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (A2). -/
noncomputable def whiteDrift (kind : Interpretation) (lam gamma sigma x : ℝ) : ℝ :=
  drift lam gamma x + kind.weight / 2 * amplitude sigma x * (sigma * (1 - 2 * x))

/-- For positive recovery and nonnegative mean contact rates, the deterministic SIS
next-generation reproduction number is the ratio `lam/gamma`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3 after (12). -/
theorem reproductionNumber_eq {lam gamma : ℝ} (hl : 0 ≤ lam) (hg : 0 < gamma) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 !![lam] !![gamma] = lam / gamma :=
  MathlibExt.Biology.Epidemiology.SIS.R0_eq hl hg

/-- For `lam ≠ 0`, `1 - gamma / lam` is an algebraic zero of the deterministic
infected-fraction drift. The derivative of the drift there is `-(lam - gamma)`.

Derived here by differentiating (12). When `0 < gamma < lam`, the root lies in `(0,1)`
and gives the endemic equilibrium. In that range the linear decay rate is `lam - gamma`,
and its reciprocal is the relaxation time.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3 and equation (12). -/
theorem drift_endemic_linearization {lam gamma : ℝ} (hl : lam ≠ 0) :
    drift lam gamma (1 - gamma / lam) = 0 ∧
      HasDerivAt (drift lam gamma) (-(lam - gamma)) (1 - gamma / lam) := by
  constructor
  · unfold drift
    field_simp
    ring
  · let x := 1 - gamma / lam
    have hid := hasDerivAt_id x
    have hf := ((hid.const_mul lam).mul ((hasDerivAt_const x (1 : ℝ)).sub hid)).sub
      (hid.const_mul gamma)
    convert hf using 1
    · funext u
      simp only [drift, Pi.mul_apply, Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq]
      dsimp [x]
      field_simp
      ring

/-- From any positive initial fraction, the explicit deterministic SIS solution tends to
`1-gamma/lam` when the mean contact rate exceeds a positive recovery rate.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3 after equation (12). -/
theorem tendsto_deterministic_endemic {lam gamma x₀ : ℝ} (hg : 0 < gamma)
    (hgl : gamma < lam) (hx : 0 < x₀) :
    Tendsto (MathlibExt.Biology.Epidemiology.SIS.sisInfected lam gamma 1 x₀) atTop
      (𝓝 (1 - gamma / lam)) := by
  simpa using MathlibExt.Biology.Epidemiology.SIS.tendsto_sisInfected_endemic
    hg.le hgl one_ne_zero hx

/-- The two short-step contact weights for differences `+1` and `-1`. The remaining
weight belongs to difference zero. Interpret these as probabilities only where they
are nonnegative and sum to at most one.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §2, equation (1). -/
noncomputable def contactJumpWeights (kappa theta mu window step count : ℝ) : ℝ × ℝ :=
  (((kappa * window) ^ 2 + theta * (mu * window - count)) * step / 2,
    ((kappa * window) ^ 2 - theta * (mu * window - count)) * step / 2)

/-- The mean of the contact increment is the difference of the two jump weights and
its raw second moment is their sum. Its variance subtracts the square of the mean.

Derived here: the term omitted from the finite-step variance in (2b) is quadratic in
`step`; (2b) supplies the first-order infinitesimal coefficient.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equations (1)–(2). -/
theorem contactJump_moments (kappa theta mu window step count : ℝ) :
    let p := contactJumpWeights kappa theta mu window step count
    let mean := theta * (mu * window - count) * step
    p.1 - p.2 = mean ∧ p.1 + p.2 - (p.1 - p.2) ^ 2 = (kappa * window) ^ 2 * step - mean ^ 2 := by
  dsimp [contactJumpWeights]
  constructor <;> ring

/-- For OU relaxation time `tau > 0` and fluctuation scale `sigma`, the covariance from
the OU amplitude `sigma/tau` and rate `1/tau` is `sigma²/(2*tau) exp(-|t-s|/tau)`.

Derived here by the parameter change from the existing stationary OU covariance.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equations (7)–(10). -/
theorem ou_covariance_reparametrized {tau : ℝ} (ht : 0 < tau) (sigma s t : ℝ) :
    ProbabilityTheory.ouStationaryCovariance (1 / tau) (sigma / tau) s t =
      sigma ^ 2 / (2 * tau) * Real.exp (-|t - s| / tau) := by
  unfold ProbabilityTheory.ouStationaryCovariance
  have h : -(1 / tau) * |t - s| = -|t - s| / tau := by ring
  rw [h]
  congr 1
  field_simp

/-- A trajectory of the SIS equation driven by a colored contact fluctuation `ξ`,
with an infected fraction in `[0,1]`. This is a pathwise equation for ordinary
fluctuation paths, not a pointwise derivative interpretation of white noise.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (13), §3.2. -/
def IsColoredSolution (lam gamma sigma : ℝ) (ξ X : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, X t ∈ Icc 0 1 ∧ HasDerivAt X (drift lam gamma (X t) + amplitude sigma (X t) * ξ t) t

/-- The mean-shifted OU contact-rate path with initial rate `initial`. The driving
amplitude is `kappa / sqrt population`, and the mean-reversion rate is `theta`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equations (5)–(8). -/
noncomputable def contactRatePath (theta mu kappa population initial : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  mu + ProbabilityTheory.ouPathSolution theta (kappa / Real.sqrt population) (initial - mu) w t

/-- For a continuous driving path the shifted OU solution satisfies the integrated
contact-rate Langevin equation.

Derived here by translating the existing centered OU path identity by the mean `mu`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (7). -/
theorem contactRatePath_integral_eq (theta mu kappa population initial : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) (t : ℝ) :
    contactRatePath theta mu kappa population initial w t =
      initial + theta *
        (∫ u in (0 : ℝ)..t, mu - contactRatePath theta mu kappa population initial w u) +
        kappa / Real.sqrt population * (w t - w 0) := by
  let X := ProbabilityTheory.ouPathSolution theta (kappa / Real.sqrt population) (initial - mu) w
  have hi : (∫ u in (0 : ℝ)..t, mu - contactRatePath theta mu kappa population initial w u) =
      -(∫ u in (0 : ℝ)..t, X u) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    simp [contactRatePath, X]
  rw [hi, contactRatePath, ProbabilityTheory.ouPathSolution_integral_eq _ _ _ hw]
  dsimp [X]
  ring

/-- Partial-fraction decomposition of the deterministic drift divided by the variance
coefficient on `0 < x < 1`, for a nonzero noise amplitude parameter `sigma`.

Derived here from (12)–(13) to evaluate the integral in (A3).

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (13), (15), and (A3). -/
theorem drift_div_amplitude_sq {x sigma : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : sigma ≠ 0)
    (lam gamma : ℝ) :
    drift lam gamma x / (amplitude sigma x) ^ 2 =
      ((lam - gamma) / x + (lam - gamma) / (1 - x) - gamma / (1 - x) ^ 2) / sigma ^ 2 := by
  have hx₀ := hx.1.ne'
  have hx₁ := (sub_pos.2 hx.2).ne'
  unfold drift amplitude
  field_simp
  ring

/-- The unnormalized white-noise density on `(0,1)` as a function of `R₀ = R` and
relative noise variance `q = sigma²/lam`. Normalization is separate.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.1, equation (15). -/
noncomputable def whiteShape (kind : Interpretation) (R q x : ℝ) : ℝ :=
  let a := 2 * (1 - R⁻¹) / q
  let b := 2 * R⁻¹ / q
  x ^ (a - 2 + kind.weight) * (1 - x) ^ (-a - 2 + kind.weight) * Real.exp (-b / (1 - x))

/-- The logarithm of the unnormalized white-noise density for `0 < x < 1`.

Derived here by taking the logarithm of the three factors in (15).

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (15). -/
noncomputable def whiteLog (kind : Interpretation) (R q x : ℝ) : ℝ :=
  let a := 2 * (1 - R⁻¹) / q
  let b := 2 * R⁻¹ / q
  (a - 2 + kind.weight) * Real.log x + (-a - 2 + kind.weight) * Real.log (1 - x) - b / (1 - x)

/-- On the open interval the white density is the exponential of its stated log shape.

Derived here from the real-power formula on positive bases.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (15). -/
theorem whiteShape_eq_exp_whiteLog (kind : Interpretation) (R q : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : whiteShape kind R q x = Real.exp (whiteLog kind R q x) := by
  unfold whiteShape whiteLog
  dsimp only
  rw [Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos (sub_pos.2 hx.2),
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The slope of the logarithm of the white-noise density on the open interval.

Derived here by differentiating (15); its zeros are the interior critical points.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (15), (B20), and (B25). -/
noncomputable def whiteSlope (kind : Interpretation) (R q x : ℝ) : ℝ :=
  let a := 2 * (1 - R⁻¹) / q
  let b := 2 * R⁻¹ / q
  (a - 2 + kind.weight) / x + (a + 2 - kind.weight) / (1 - x) - b / (1 - x) ^ 2

/-- The white log shape has the stated logarithmic slope at each interior point.

Derived here by the derivative rules for log, reciprocal, and affine functions.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (15), (B20), and (B25). -/
theorem hasDerivAt_whiteLog (kind : Interpretation) (R q : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (whiteLog kind R q) (whiteSlope kind R q x) x := by
  have hx₀ := hx.1.ne'
  have hx₁ := (sub_pos.2 hx.2).ne'
  let a := 2 * (1 - R⁻¹) / q
  let b := 2 * R⁻¹ / q
  have h₁ := (Real.hasDerivAt_log hx₀).const_mul (a - 2 + kind.weight)
  have ho := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have h₂ := ((Real.hasDerivAt_log hx₁).comp x ho).const_mul (-a - 2 + kind.weight)
  have h₃ := ((hasDerivAt_inv hx₁).comp x ho).const_mul b
  convert (h₁.add h₂).sub h₃ using 1
  · funext t
    simp [whiteLog, a, b, div_eq_mul_inv]
  · dsimp [whiteSlope, a, b]
    ring

/-- The quadratic for the interior critical points in Appendix B, in a single formula
for both white-noise interpretations. Here `w=(2-ϖ)q/2`.

Derived here by uniformly rescaling (B20) and (B25).

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (B20) and (B25). -/
noncomputable def modeQuadratic (kind : Interpretation) (R q x : ℝ) : ℝ :=
  let w := (2 - kind.weight) * q / 2
  2 * w * x ^ 2 + (1 - 3 * w) * x + w - (1 - R⁻¹)

/-- At interior points and nonzero relative noise variance, clearing the denominators
of the log slope gives minus twice the mode quadratic.

Derived here by collecting coefficients of `x`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (B20) and (B25). -/
theorem whiteSlope_mul_eq_modeQuadratic (kind : Interpretation) (R : ℝ) {q x : ℝ}
    (hq : q ≠ 0) (hx : x ∈ Ioo (0 : ℝ) 1) :
    q * x * (1 - x) ^ 2 * whiteSlope kind R q x = -2 * modeQuadratic kind R q x := by
  have hx₀ := hx.1.ne'
  have hx₁ := (sub_pos.2 hx.2).ne'
  unfold whiteSlope modeQuadratic
  dsimp only
  field_simp
  ring

/-- For a Stratonovich density with `R₀=4/3` and relative variance `16`, the log-slope
is negative, positive, and negative at the three ordered interior points shown.

Derived here as a counterexample certificate to the unrestricted unimodality wording;
these parameters satisfy `1 < R₀ < 1.5`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.1 Type 1 and (B25). -/
theorem stratonovich_largeNoise_slopes :
    whiteSlope .stratonovich (4 / 3) 16 (1 / 2) < 0 ∧
      0 < whiteSlope .stratonovich (4 / 3) 16 (3 / 4) ∧
      whiteSlope .stratonovich (4 / 3) 16 (19 / 20) < 0 := by
  norm_num [whiteSlope, Interpretation.weight]

/-- The Stratonovich density shape at `R₀=4/3` and relative variance `16` is not
monotone up to a single mode and antitone afterwards, even allowing endpoint modes.

Derived here: its logarithm has a negative slope at `1/2` and a positive slope at
`3/4`, contradicting either placement of a putative turning point.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.1 Type 1 and (B25). -/
theorem stratonovich_largeNoise_not_unimodal :
    ¬ ∃ m ∈ Icc (0 : ℝ) 1,
      MonotoneOn (whiteShape .stratonovich (4 / 3) 16) (Ioo 0 m) ∧
      AntitoneOn (whiteShape .stratonovich (4 / 3) 16) (Ioo m 1) := by
  let f := whiteShape .stratonovich (4 / 3) 16
  let g := whiteLog .stratonovich (4 / 3) 16
  have hfg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : f x = Real.exp (g x) :=
    whiteShape_eq_exp_whiteLog .stratonovich (4 / 3) 16 hx
  rintro ⟨m, hm, hm₁, hm₂⟩
  by_cases h : (1 / 2 : ℝ) < m
  · have hmono : MonotoneOn g (Ioo 0 m) := by
      intro a ha b hb hab
      have hs : f a ≤ f b := hm₁ ha hb hab
      rw [hfg ⟨ha.1, ha.2.trans_le hm.2⟩, hfg ⟨hb.1, hb.2.trans_le hm.2⟩] at hs
      exact Real.exp_le_exp.mp hs
    have hx : (1 / 2 : ℝ) ∈ Ioo 0 m := ⟨by norm_num, h⟩
    have hx' : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
    have hd : 0 ≤ derivWithin g (Ioo 0 m) (1 / 2) := hmono.derivWithin_nonneg
    have hh := hasDerivAt_whiteLog .stratonovich (4 / 3) 16 hx'
    change HasDerivAt g (whiteSlope .stratonovich (4 / 3) 16 (1 / 2)) (1 / 2) at hh
    rw [hh.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioo hx)] at hd
    exact (not_le_of_gt stratonovich_largeNoise_slopes.1) hd
  · have hanti : AntitoneOn g (Ioo m 1) := by
      intro a ha b hb hab
      have hs : f b ≤ f a := hm₂ ha hb hab
      rw [hfg ⟨hm.1.trans_lt hb.1, hb.2⟩, hfg ⟨hm.1.trans_lt ha.1, ha.2⟩] at hs
      exact Real.exp_le_exp.mp hs
    have hx : (3 / 4 : ℝ) ∈ Ioo m 1 := ⟨by linarith [le_of_not_gt h], by norm_num⟩
    have hx' : (3 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
    have hd : derivWithin g (Ioo m 1) (3 / 4) ≤ 0 := hanti.derivWithin_nonpos
    have hh := hasDerivAt_whiteLog .stratonovich (4 / 3) 16 hx'
    change HasDerivAt g (whiteSlope .stratonovich (4 / 3) 16 (3 / 4)) (3 / 4) at hh
    rw [hh.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioo hx)] at hd
    exact (not_le_of_gt stratonovich_largeNoise_slopes.2.1) hd

/-- The two expressions for the Itô integrability threshold are equivalent for positive
contact and recovery rates.

Derived here by multiplying both inequalities by their positive denominators.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.1, equation (16). -/
theorem ito_threshold_equiv {lam gamma : ℝ} (hl : 0 < lam) (hg : 0 < gamma) (sigma : ℝ) :
    sigma ^ 2 / lam < 2 * (1 - (lam / gamma)⁻¹) ↔ 1 < lam / gamma - sigma ^ 2 / (2 * gamma) := by
  rw [inv_div]
  have h₁ : 2 * (1 - gamma / lam) = 2 * (lam - gamma) / lam := by field_simp
  have h₂ : lam / gamma - sigma ^ 2 / (2 * gamma) = (2 * lam - sigma ^ 2) / (2 * gamma) := by
    field_simp
  rw [h₁, div_lt_div_iff_of_pos_right hl, h₂, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The inverse substitution `u ↦ u/(1+u)` for the odds `u=x/(1-x)`.

Derived here to put the integrability calculation for (15) on the positive half-line.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (15) and Appendix B. -/
noncomputable def inverseOdds (u : ℝ) : ℝ := u / (1 + u)

/-- For positive odds, the inverse substitution lands in `(0,1)`, recovers the odds on
applying `x/(1-x)`, and has Jacobian `(1+u)⁻²`.

Derived here by elementary rational algebra and differentiation.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (15) and Appendix B. -/
theorem inverseOdds_properties {u : ℝ} (hu : 0 < u) :
    inverseOdds u ∈ Ioo (0 : ℝ) 1 ∧ inverseOdds u / (1 - inverseOdds u) = u ∧
      HasDerivAt inverseOdds ((1 + u) ^ 2)⁻¹ u := by
  have hd : 0 < 1 + u := by linarith
  have hc : 1 - u / (1 + u) = (1 + u)⁻¹ := by
    field_simp
    ring
  refine ⟨⟨div_pos hu hd, (div_lt_one hd).2 (by linarith)⟩, ?_, ?_⟩
  · rw [inverseOdds, hc]
    field_simp
  · have h := (hasDerivAt_id u).div ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)) hd.ne'
    convert h using 1
    · rfl
    · change ((1 + u) ^ 2)⁻¹ = (1 * (1 + u) - u * (0 + 1)) / (1 + u) ^ 2
      rw [show 1 * (1 + u) - u * (0 + 1) = 1 by ring, one_div]

/-- In positive odds, the white log shape becomes a logarithmic power in `u`, a
logarithmic power in `1+u`, and a linear exponential term. The Jacobian in
`inverseOdds_properties` subtracts two from the exponent of `1+u` for integration.

Derived here by substituting `x=u/(1+u)` into (15).

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (15) and Appendix B. -/
theorem whiteLog_inverseOdds (kind : Interpretation) (R q : ℝ) {u : ℝ} (hu : 0 < u) :
    whiteLog kind R q (inverseOdds u) =
      (2 * (1 - R⁻¹) / q - 2 + kind.weight) * Real.log u +
        (4 - 2 * kind.weight) * Real.log (1 + u) - 2 * R⁻¹ / q * (1 + u) := by
  have hd : 0 < 1 + u := by linarith
  have hc : 1 - u / (1 + u) = (1 + u)⁻¹ := by
    field_simp
    ring
  simp only [whiteLog, inverseOdds, hc, Real.log_div hu.ne' hd.ne', Real.log_inv, div_inv_eq_mul]
  ring

end Domains.Biology.Epidemiology.NoisyContactSIS
