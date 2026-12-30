/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SIS
public import MathlibExt.Probability.OrnsteinUhlenbeckDeterministicStart
import MathlibExt.Probability.BrownianQuadraticVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIS fluctuation variance below the outbreak threshold

`powerLaw` concerns two different linearizations. At a fixed transmission rate, the limit
as time tends to infinity is the variance of an Ornstein–Uhlenbeck process in equilibrium.
With a linearly increasing rate, `movingProcess` is the mild solution of the linearized
equation. Its variance at a finite time can be compared with the frozen value at that time.
Neither variance describes a stationary distribution of the nonlinear noisy model.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.SlowNoise

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The infected fraction's drift in the SIS model of total population one. -/
def drift (β γ i : ℝ) := β*i*(1-i)-γ*i

/-- Frozen stationary variance of the disease-free linearization for `β < γ`. -/
def frozen (β γ σ : ℝ) := σ ^ 2 / (2 * (γ - β))

/-- Propagation from `s` to `t` under the linear drift `β₀ + ε t - γ`. -/
def kernel (β₀ γ ε s t : ℝ) :=
  Real.exp ((β₀ - γ) * (t - s) + ε / 2 * (t ^ 2 - s ^ 2))

/-- The propagator starts at one and solves the scalar linear equation with the
instantaneous disease-free derivative as coefficient. -/
theorem kernel_spec (β₀ γ ε s : ℝ) :
    kernel β₀ γ ε s s = 1 ∧ ∀ t, HasDerivAt (kernel β₀ γ ε s)
      ((β₀ + ε * t - γ) * kernel β₀ γ ε s t) t := by
  refine ⟨by simp [kernel], fun t => ?_⟩
  have h := hasDerivAt_id' t
  apply (((h.sub_const s).const_mul (β₀ - γ)).fun_add
    (((h.pow 2).sub_const (s ^ 2)).const_mul (ε / 2))).exp.congr_deriv
  simp only [kernel, Pi.pow_apply]
  ring

/-- Finite-time variance integral in the lag variable `u = t - s`, for a deterministic
start and affine transmission rate `β₀ + ε t`. -/
def moving (β₀ γ σ ε t : ℝ) :=
  σ ^ 2 * ∫ u in (0 : ℝ)..t, Real.exp (-2 * (γ - (β₀ + ε * t)) * u - ε * u ^ 2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Mild linear response to additive Brownian noise from the deterministic value `x₀`.
Use a measurable version of each coordinate in the natural filtration of the driver. -/
def movingProcess (hB : IsBrownianReal B P) (β₀ γ σ ε x₀ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let W := fun s => (hB.toIsPreBrownianReal.aemeasurable s).mk (B s)
  let F := Filtration.natural W fun s =>
    (hB.toIsPreBrownianReal.aemeasurable s).measurable_mk.stronglyMeasurable
  kernel β₀ γ ε 0 t * x₀ + σ * itoIntegral P F W (fun s _ => kernel β₀ γ ε s t) t ω

private theorem response_variance {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hw : ∀ s, Measurable (W s)) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ≥0) (a σ : ℝ) :
    let F := Filtration.natural W fun s => (hw s).stronglyMeasurable
    Var[fun ω => a + σ * itoIntegral P F W (fun u _ => g u) t ω; P] =
      σ ^ 2 * ∫ u in (0 : ℝ)..t, g u ^ 2 := by
  intro F
  have := hW.isGaussianProcess.isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun u _ => g u
  let I := itoIntegral P F W H
  have happ (r) : IsItoApproximable P F H r :=
    ⟨measurable_restrictIoc ((hg.measurable.comp (NNReal.continuous_coe.measurable.comp
      measurable_real_toNNReal)).comp measurable_fst) r, _,
      tendsto_integrandDist_riemann (F := F) (P := P) hg r⟩
  have hF : Adapted F W := adapted_natural_of_measurable hw
  have hInd := hW.indep_natural hw
  have hm : Martingale I F P := martingale_itoIntegral hW hF hInd happ
  have hiso (r) := lintegral_itoIntegral_sq hW hF hInd (happ r)
  have hzero : I 0 =ᵐ[P] 0 := by
    have h : ∫⁻ ω, ‖I 0 ω‖ₑ ^ 2 ∂P = 0 := by simpa [I] using hiso 0
    have ha := (lintegral_eq_zero_iff' ((hm.integrable 0).aemeasurable.eNorm.pow_const 2)).mp h
    filter_upwards [ha] with ω hω
    simpa using hω
  have hmean : ∫ ω, I t ω ∂P = 0 := by
    have he := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
    simpa [integral_congr_ae hzero] using he.symm
  change Var[fun ω => a + σ * I t ω; P] = _
  rw [variance_const_add ((hm.integrable t).const_mul σ).aestronglyMeasurable,
    variance_const_mul, variance, evariance, hmean]
  simp only [sub_zero]
  have hsq (ω : Ω) : (∫⁻ u in Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) =
      ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u ^ 2) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp only [H, Real.coe_toNNReal _ hu.1.le, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hint : IntegrableOn (fun u => g u ^ 2) (Ioc 0 (t : ℝ)) volume :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold I
  rw [hiso t]
  simp_rw [hsq]
  rw [lintegral_const, measure_univ, mul_one, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun u => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun u => sq_nonneg _),
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)]

/-- The variance of the moving linear response is the lag integral, independently of the
initial value, for every real Brownian motion and nonnegative time. -/
theorem variance_movingProcess (hB : IsBrownianReal B P) (β₀ γ σ ε x₀ : ℝ) (t : ℝ≥0) :
    Var[movingProcess hB β₀ γ σ ε x₀ t; P] = moving β₀ γ σ ε t := by
  have h := hB.toIsPreBrownianReal
  let W := fun s => (h.aemeasurable s).mk (B s)
  have hw : ∀ s, Measurable (W s) := fun s => (h.aemeasurable s).measurable_mk
  have hW : IsPreBrownianReal W P := h.congr fun s => (h.aemeasurable s).ae_eq_mk
  have hg : Continuous (fun s : ℝ => kernel β₀ γ ε s t) := by unfold kernel; fun_prop
  refine (response_variance hW hw hg t (kernel β₀ γ ε 0 t * x₀) σ).trans ?_
  let f := fun u : ℝ => Real.exp (-2 * (γ - (β₀ + ε * t)) * u - ε * u ^ 2)
  have he : (∫ s in (0 : ℝ)..t, f (t - s)) = ∫ u in (0 : ℝ)..t, f u := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  change _ = σ ^ 2 * ∫ u in (0 : ℝ)..t, f u
  rw [← he]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [kernel, f, sq, ← Real.exp_add]
  congr 1
  ring

private theorem lag_moment {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    2 * d * (∫ u in (0 : ℝ)..t, u ^ 2 * Real.exp (-2 * d * u)) ≤ 1 / (2 * d ^ 2) := by
  let f := fun u : ℝ => Real.exp (-2 * d * u) * (u ^ 2 + u / d + 1 / (2 * d ^ 2))
  have hf (u : ℝ) : HasDerivAt f (-2 * d * (u ^ 2 * Real.exp (-2 * d * u))) u := by
    have h := (((hasDerivAt_id' u).pow 2).add ((hasDerivAt_id' u).div_const d)).add_const
      (1 / (2 * d ^ 2))
    convert (((hasDerivAt_id' u).const_mul (-2 * d)).exp.mul h) using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f' := fun u => -2 * d * (u ^ 2 * Real.exp (-2 * d * u)))
    (fun u _ => hf u) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_const_mul, show f 0 = 1 / (2 * d ^ 2) by simp [f]] at eq
  have hft : 0 ≤ f t := by unfold f; positivity
  linarith only [eq, hft]

private theorem lag_bound {d ε t : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    let E := 1 - 2 * d * ∫ u in (0 : ℝ)..t, Real.exp (-2 * d * u - ε * u ^ 2)
    0 ≤ E ∧ E ≤ Real.exp (-2 * d * t) + ε / (2 * d ^ 2) := by
  let f := fun u => Real.exp (-2 * d * u)
  let g := fun u => Real.exp (-2 * d * u - ε * u ^ 2)
  have hf : IntervalIntegrable f volume 0 t := by
    apply Continuous.intervalIntegrable; unfold f; fun_prop
  have hg : IntervalIntegrable g volume 0 t := by
    apply Continuous.intervalIntegrable; unfold g; fun_prop
  have hm : IntervalIntegrable (fun u => u ^ 2 * f u) volume 0 t := by
    apply Continuous.intervalIntegrable; unfold f; fun_prop
  have upper := intervalIntegral.integral_mono_on ht hg hf fun u _ =>
    Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hε (sq_nonneg u)))
  have lower := intervalIntegral.integral_mono_on ht (hf.sub (hm.const_mul ε)) hg (by
    intro u _
    unfold g
    rw [sub_eq_add_neg (-2 * d * u), Real.exp_add]
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(ε * u ^ 2))) (Real.exp_pos
      (-2 * d * u)).le
    unfold f
    linarith only [he])
  change (∫ u in (0 : ℝ)..t, f u - ε * (u ^ 2 * f u)) ≤ _ at lower
  rw [intervalIntegral.integral_sub hf (hm.const_mul ε), intervalIntegral.integral_const_mul]
    at lower
  have eq : 2 * d * (∫ u in (0 : ℝ)..t, f u) = 1 - Real.exp (-2 * d * t) := by
    unfold f
    rw [intervalIntegral.integral_comp_mul_left Real.exp (by positivity : -2 * d ≠ 0),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp
    ring
  have mom : 2 * d * (∫ u in (0 : ℝ)..t, u ^ 2 * f u) ≤ 1 / (2 * d ^ 2) := lag_moment hd ht
  have err := mul_le_mul_of_nonneg_left mom hε
  rw [← mul_div_assoc, mul_one] at err
  have h : 0 ≤ 2 * d := by positivity
  change 0 ≤ 1 - 2 * d * (∫ u in (0 : ℝ)..t, g u) ∧
    1 - 2 * d * (∫ u in (0 : ℝ)..t, g u) ≤ _
  constructor
  · linarith only [eq, mul_le_mul_of_nonneg_left upper h, Real.exp_pos (-2 * d * t)]
  · linarith only [eq, mul_le_mul_of_nonneg_left lower h, err]

open MathlibExt.Biology.Epidemiology

universe u

/-- **Deterministic limits and linear responses.** Let `γ` and `σ` be positive.
The deterministic drift has two equilibrium branches for `β > 0` with opposite derivatives
that exchange signs at `β = γ`. For unit total and nonnegative transmission rate the infected
fraction tends to zero for `β ≤ γ` from any nonnegative start and to the endemic level for
`β > γ` from any positive start.

At fixed `β < γ` the linearization driven by additive Brownian increments solves the
Ornstein–Uhlenbeck equation. Its limiting variance from any deterministic start is
`σ² / (2 (γ - β)) = σ² / (2 γ (1 - β/γ))`, which diverges as `β/γ` increases to one.
For `β(t) = β₀ + ε t` with `ε > 0` and gap `d = γ - β(t) > 0`, the relative deficit of the
moving linear variance is between zero and `exp(-2 d t) + ε/(2 d²)`, derived here. Thus the
inverse-gap law applies after the initial transient when the gap is large compared with `√ε`.
No approximation of the nonlinear stochastic equation is asserted. -/
theorem linearResponse (γ σ : ℝ) (hγ : 0 < γ) (hσ : 0 < σ) :
    (∀ β : ℝ, 0 < β → drift β γ 0 = 0 ∧ drift β γ (1 - γ / β) = 0 ∧
      HasDerivAt (drift β γ) (β - γ) 0 ∧ HasDerivAt (drift β γ) (γ - β) (1 - γ / β)) ∧
    (∀ (β : ℝ) (S I : ℝ → ℝ), 0 ≤ β → SIS.IsSolution β γ 1 S I → S 0 + I 0 = 1 →
      (β ≤ γ → 0 ≤ I 0 → Tendsto I atTop (𝓝 0)) ∧
      (γ < β → 0 < I 0 → Tendsto I atTop (𝓝 (1 - γ / β)))) ∧
    (∀ β : ℝ, β < γ → frozen β γ σ = σ ^ 2 / (2 * γ * (1 - β / γ)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B P → ∀ x₀ : ℝ,
        let X (s : ℝ) (ω : Ω) := ouPathSolution (γ - β) σ x₀ (fun u => B u.toNNReal ω) s
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = x₀ + (β - γ) * (∫ u in (0 : ℝ)..t, X u ω) +
          σ * (B t ω - B 0 ω)) ∧
        Tendsto (fun t : ℝ≥0 => Var[X t; P]) atTop (𝓝 (frozen β γ σ))) ∧
    Tendsto (fun r : ℝ => frozen (γ * r) γ σ) (𝓝[<] 1) atTop ∧
    ∀ (β₀ ε : ℝ) (t : ℝ≥0), 0 < ε → β₀ + ε * t < γ →
      let d := γ - (β₀ + ε * t)
      let E := 1 - moving β₀ γ σ ε t / frozen (β₀ + ε * t) γ σ
      HasDerivAt (fun s => β₀ + ε * s) ε (t : ℝ) ∧
      (0 ≤ E ∧ E ≤ Real.exp (-2 * d * t) + ε / (2 * d ^ 2)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
        (hB : IsBrownianReal B P) (x₀ : ℝ),
        Var[movingProcess hB β₀ γ σ ε x₀ t; P] = moving β₀ γ σ ε t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    refine ⟨by simp [drift], ?_, ?_, ?_⟩
    · unfold drift
      field_simp
      ring
    · have he : drift β γ = fun i => β * (1 - i) * i - γ * i := by
        funext i
        rw [drift, mul_right_comm]
      rw [he]
      simpa [Matrix.sub_apply] using
        SIS.hasDerivAt_infectedField_zero (β := β) γ (one_ne_zero : (1 : ℝ) ≠ 0)
    · have h := hasDerivAt_id' (1 - γ / β)
      apply (((h.const_mul β).fun_mul (h.const_sub 1)).fun_sub (h.const_mul γ)).congr_deriv
      field_simp
      ring
  · intro β S I hβ h hN
    refine ⟨fun hle => h.tendsto_infected_zero hβ hγ hle zero_lt_one hN, ?_⟩
    intro hlt hi
    simpa only [one_mul] using h.tendsto_infected_endemic hγ.le hlt zero_lt_one hN hi
  · intro β hβ
    constructor
    · unfold frozen
      congr 1
      field_simp
    intro Ω _ P B hB x₀ X
    refine ⟨?_, (hB.ouPathSolution_deterministic_start (sub_pos.mpr hβ) σ x₀).2.2.2.2.2⟩
    filter_upwards [hB.cont] with ω hω
    intro t
    have eq := ouPathSolution_integral_eq (γ - β) σ x₀ (w := fun s => B s.toNNReal ω)
      (hω.comp continuous_real_toNNReal) (t : ℝ)
    rw [sub_eq_add_neg x₀, ← neg_mul, neg_sub] at eq
    simpa only [X, Real.toNNReal_coe, Real.toNNReal_zero] using eq
  · have hgap : Tendsto (fun r : ℝ => 2 * (γ - γ * r)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun r : ℝ => 2 * (γ - γ * r)) := by fun_prop
        simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos zero_lt_two (sub_pos.mpr (mul_lt_of_lt_one_right hγ hr))
    simp only [frozen, div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp hgap).const_mul_atTop (pow_pos hσ 2)
  · intro β₀ ε t hε hβ d E
    refine ⟨?_, ?_, fun _ _ _ _ hB x₀ => variance_movingProcess hB β₀ γ σ ε x₀ t⟩
    · simpa only [mul_one] using ((hasDerivAt_id' (t : ℝ)).const_mul ε).const_add β₀
    · have hd : 0 < d := sub_pos.mpr hβ
      have hE : E = 1 - 2 * d * ∫ u in (0 : ℝ)..t, Real.exp (-2 * d * u - ε * u ^ 2) := by
        unfold E moving frozen d
        rw [div_div_eq_mul_div]
        field_simp
      rw [hE]
      exact lag_bound hd hε.le t.2

/-- **SIS variance scaling near the outbreak threshold.** For positive `γ`, `σ` and `β`,
the two equilibria have opposite drift derivatives `β - γ` and `γ - β`. With `β < γ` frozen,
the limiting variance of the Ornstein–Uhlenbeck linearization from any deterministic start
is `σ² / (2 (γ - β)) = σ² / (2 γ (1 - β/γ))`. It diverges as `β/γ` tends to one from below.

For `β(t) = β₀ + ε t` with `β₀, ε > 0`, `t ≥ 0` and `d = γ - β(t) > 0`, the relative deficit
of the moving linear variance is between zero and `exp(-2 d t) + ε/(2 d²)`, derived here.
This controls the error after the transient for gaps large compared with `√ε`. Positivity
of `β` and `β₀` specifies the model; the variance comparisons themselves need only the gaps.

Source: Andreas Widder, Christian Kuehn, *Heterogeneous population dynamics and scaling laws
near epidemic outbreaks*, arXiv (2014). Section 5.3 (warning signs for the fast–slow
stochastic model). <https://doi.org/10.48550/arXiv.1411.7323>. Published version:
Mathematical Biosciences and Engineering 13(5) (2016), 1093–1118,
<https://doi.org/10.3934/mbe.2016032>; the locator above refers to the arXiv
version (not read; unverified). -/
theorem powerLaw : ∀ γ σ : ℝ, 0 < γ → 0 < σ →
  (∀ β : ℝ, 0 < β → drift β γ 0 = 0 ∧ drift β γ (1-γ/β) = 0 ∧
    HasDerivAt (drift β γ) (β-γ) 0 ∧ HasDerivAt (drift β γ) (γ-β) (1-γ/β)) ∧
  (∀ β : ℝ, 0 < β → β < γ → frozen β γ σ = σ^2 / (2*γ*(1-β/γ)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ x₀ : ℝ,
      let X := fun (t : ℝ≥0) (w : Ω) => ouPathSolution (γ-β) σ x₀ (fun s => B s.toNNReal w) t
      Tendsto (fun t => Var[X t; P]) atTop (𝓝 (frozen β γ σ))) ∧
  Tendsto (fun r : ℝ => frozen (γ*r) γ σ) (𝓝[<] 1) atTop ∧
  ∀ β₀ ε t : ℝ, 0 < β₀ → 0 < ε → 0 ≤ t → β₀+ε*t < γ →
    let d := γ-(β₀+ε*t)
    let E := 1 - moving β₀ γ σ ε t / frozen (β₀+ε*t) γ σ
    0 ≤ E ∧ E ≤ Real.exp (-2*d*t) + ε/(2*d^2) := by
  intro γ σ hγ hσ
  obtain ⟨branches, _, fixed, limit, ramp⟩ := linearResponse.{0} γ σ hγ hσ
  refine ⟨branches, ?_, limit, ?_⟩
  · intro β _ hβ
    exact ⟨(fixed β hβ).1, fun Ω _ P B hB x₀ => ((fixed β hβ).2 Ω P B hB x₀).2⟩
  · intro β₀ ε t _ hε ht hβ
    exact (ramp β₀ ε ⟨t, ht⟩ hε hβ).2.1

end Domains.Biology.Epidemiology.SlowNoise
