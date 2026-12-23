/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Kernel.DensityMap
public import MathlibExt.Probability.Process.JumpFlow.Semigroup
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Integral

/-!
# The semigroup of a jump flow on integrable densities

A jump flow whose flow and jump map pull null sets of a reference measure back to null sets acts on
the integrable densities with respect to this measure.

## Main definitions

* `ProbabilityTheory.JumpFlow.Nonsingular`: the flow and the jump map are nonsingular.
* `ProbabilityTheory.JumpFlow.semigroup`: the induced semigroup of linear maps on `L¹`.

## Main results

* `ProbabilityTheory.JumpFlow.kernelAt_comp_withDensity`: the semigroup gives the density of the law
  at each time.
* `ProbabilityTheory.JumpFlow.semigroup_add`: the semigroup property.
* `ProbabilityTheory.JumpFlow.continuous_semigroup`: strong continuity, when the flow is a
  translation in suitable coordinates.
* `ProbabilityTheory.JumpFlow.integral_mul_semigroup_sub`: the Kolmogorov forward equation in weak
  form.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.JumpFlow

variable {E : Type*} [MeasurableSpace E] {F : JumpFlow E} {m : Measure E}

/-- **Nonsingular jump flow.** The flow at each nonnegative time and the jump map pull null sets of
the reference measure `m` back to null sets. -/
structure Nonsingular (F : JumpFlow E) (m : Measure E) : Prop where
  flow : ∀ t, 0 ≤ t → QuasiMeasurePreserving (F.flow t) m m
  jump : QuasiMeasurePreserving F.jump m m

private lemma Nonsingular.ae_withJumps_null [SFinite m] (hF : F.Nonsingular m) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {N : Set E} (hN : MeasurableSet N) (hN0 : m N = 0) :
    ∀ᵐ z ∂m, F.withJumps n (t, z) N = 0 := by
  have hNae : ∀ᵐ z ∂m, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  induction n generalizing t with
  | zero =>
    filter_upwards [(hF.flow t ht).ae hNae] with z hz
    change F.survive (t, z) N = 0
    simp [survive_apply, smul_apply, Measure.dirac_apply' _ hN, hz]
  | succ n ih =>
    have hm : Measurable fun q : ℝ × E => F.withJumps n q N := Kernel.measurable_coe _ hN
    have hm' : Measurable fun p : E × ℝ => F.withJumps n (t - p.2, F.jump (F.flow p.2 p.1)) N :=
      hm.comp (by fun_prop)
    have hm2 : Measurable fun p : E × ℝ => ENNReal.ofReal (F.density p.1 p.2) *
        F.withJumps n (t - p.2, F.jump (F.flow p.2 p.1)) N := by
      fun_prop
    have h1 : ∀ z, F.withJumps (n + 1) (t, z) N = ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal (F.density z s) * F.withJumps n (t - s, F.jump (F.flow s z)) N := by
      intro z
      change (F.withJumps n ∘ₖ F.firstJump) (t, z) N = _
      rw [Kernel.comp_apply' _ _ _ hN, F.lintegral_firstJump hm]
    have h2 : ∫⁻ z, (∫⁻ s in Ioc 0 t, ENNReal.ofReal (F.density z s) *
        F.withJumps n (t - s, F.jump (F.flow s z)) N) ∂m = 0 := by
      rw [lintegral_lintegral_swap hm2.aemeasurable,
        setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun s hs => ?_]
      · simp
      · have hm3 : Measurable fun z => ENNReal.ofReal (F.density z s) *
            F.withJumps n (t - s, F.jump (F.flow s z)) N :=
          hm2.comp (f := fun z => (z, s)) (by fun_prop)
        simp only
        rw [lintegral_eq_zero_iff hm3]
        filter_upwards [(hF.flow s hs.1.le).ae (hF.jump.ae (ih (sub_nonneg.2 hs.2)))] with z hz
        rw [hz, mul_zero]
        rfl
    rw [lintegral_eq_zero_iff (Measurable.lintegral_prod_right' hm2)] at h2
    filter_upwards [h2] with z hz
    rw [h1, hz]
    rfl

/-- **Nonsingular jump flows preserve absolute continuity.** If the jump flow is nonsingular for the
s-finite measure `m`, then the image of `m` under the transition kernel at any time `t ≥ 0` is
absolutely continuous with respect to `m`. -/
theorem Nonsingular.kernelAt_comp_absolutelyContinuous [SFinite m] (hF : F.Nonsingular m) {t : ℝ}
    (ht : 0 ≤ t) : F.kernelAt t ∘ₘ m ≪ m := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.bind_apply hN (Kernel.aemeasurable _),
    lintegral_eq_zero_iff (Kernel.measurable_coe _ hN)]
  filter_upwards [ae_all_iff.2 fun n => hF.ae_withJumps_null n ht hN hN0] with z hz
  rw [kernelAt, Kernel.comap_apply, transition, Kernel.sum_apply' _ _ hN]
  simp [hz]

variable [SigmaFinite m]

/-- **Semigroup of a nonsingular jump flow on densities.** Let the jump flow be nonsingular for the
σ-finite measure `m`. The linear map on `L¹(m)` at time `t` maps the density of the initial law to
the density of the law at time `t`. -/
noncomputable def semigroup (hF : F.Nonsingular m) (t : ℝ≥0) : Lp ℝ 1 m →ₗ[ℝ] Lp ℝ 1 m :=
  (F.kernelAt t).densityMap (hF.kernelAt_comp_absolutelyContinuous t.2)

/-- **Duality between densities and functions.** For a bounded measurable function `h`, the integral
of `h` against the density at time `t` is the integral of the expected value of `h` at time `t`
against the initial density. -/
theorem integral_mul_semigroup (hF : F.Nonsingular m) (t : ℝ≥0) (f : Lp ℝ 1 m) {h : E → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) :
    ∫ y, h y * semigroup hF t f y ∂m = ∫ z, F.expect h t z * f z ∂m :=
  (F.kernelAt t).integral_mul_densityMap _ f hh hM

lemma semigroup_nonneg (hF : F.Nonsingular m) (t : ℝ≥0) {f : Lp ℝ 1 m} (hf : ∀ᵐ z ∂m, 0 ≤ f z) :
    ∀ᵐ z ∂m, 0 ≤ semigroup hF t f z :=
  (F.kernelAt t).densityMap_nonneg _ hf

lemma norm_semigroup_of_nonneg (hF : F.Nonsingular m) (t : ℝ≥0) {f : Lp ℝ 1 m}
    (hf : ∀ᵐ z ∂m, 0 ≤ f z) : ‖semigroup hF t f‖ = ‖f‖ :=
  (F.kernelAt t).norm_densityMap_of_nonneg _ hf

/-- **Density at time `t`.** If the initial law of a nonsingular jump flow has the nonnegative
density `f` with respect to `m`, then the law at time `t` has the density `semigroup hF t f`. -/
theorem kernelAt_comp_withDensity (hF : F.Nonsingular m) (t : ℝ≥0) {f : Lp ℝ 1 m}
    (hf : ∀ᵐ z ∂m, 0 ≤ f z) : F.kernelAt t ∘ₘ (m.withDensity fun z => ENNReal.ofReal (f z)) =
      m.withDensity fun z => ENNReal.ofReal (semigroup hF t f z) :=
  (F.kernelAt t).comp_withDensity_eq _ hf

lemma semigroup_zero (hF : F.Nonsingular m) : semigroup hF 0 = LinearMap.id := by
  ext1 f
  refine L1.ext_of_forall_integral_mul_eq fun h hh hM => ?_
  rw [integral_mul_semigroup hF 0 f hh hM]
  simp [F.expect_zero hh hM]

/-- **Semigroup property.** The map at time `s + t` is the composition of the maps at the times `s`
and `t`. -/
theorem semigroup_add (hF : F.Nonsingular m) (s t : ℝ≥0) :
    semigroup hF (s + t) = (semigroup hF s).comp (semigroup hF t) := by
  ext1 f
  refine L1.ext_of_forall_integral_mul_eq fun h hh hM => ?_
  rw [LinearMap.comp_apply, integral_mul_semigroup hF _ _ hh hM,
    integral_mul_semigroup hF _ _ hh hM,
    integral_mul_semigroup hF t f (h := F.expect h s)
      (F.measurable_expect hh measurable_const measurable_id) (F.abs_expect_le hM s)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [add_comm s t, NNReal.coe_add, F.expect_add hh hM t.coe_nonneg s.coe_nonneg]

/-! ### Strong continuity -/

private lemma norm_semigroup_sub_le (hF : F.Nonsingular m) (f : Lp ℝ 1 m) {s t : ℝ≥0}
    (hst : s ≤ t) : ‖semigroup hF t f - semigroup hF s f‖ ≤ ‖semigroup hF (t - s) f - f‖ := by
  have h1 : semigroup hF t f - semigroup hF s f =
      semigroup hF s (semigroup hF (t - s) f - f) := by
    rw [map_sub, ← LinearMap.comp_apply, ← semigroup_add, add_tsub_cancel_of_le hst]
  rw [h1]
  exact (F.kernelAt s).norm_densityMap_le _ _

private lemma continuous_semigroup_of_tendsto_zero (hF : F.Nonsingular m) (f : Lp ℝ 1 m)
    (h0 : Tendsto (fun t => semigroup hF t f) (𝓝 0) (𝓝 f)) :
    Continuous fun t => semigroup hF t f := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : Tendsto (fun s : ℝ≥0 => (s - t) + (t - s)) (𝓝 t) (𝓝 0) := by
    have : Continuous fun s : ℝ≥0 => (s - t) + (t - s) := by fun_prop
    simpa using this.tendsto t
  have h2 : Tendsto (fun s : ℝ≥0 => ‖semigroup hF ((s - t) + (t - s)) f - f‖) (𝓝 t) (𝓝 0) := by
    simpa using ((h0.comp h1).sub_const f).norm
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h2
  rcases le_total s t with hst | hst
  · rw [norm_sub_rev, tsub_eq_zero_of_le hst, zero_add]
    exact norm_semigroup_sub_le hF f hst
  · rw [tsub_eq_zero_of_le hst, add_zero]
    exact norm_semigroup_sub_le hF f hst

/-- **Strong continuity for a flow conjugate to a translation.** Let `Ψ` be a measurable map from
the state space to a finite-dimensional real normed space with a Haar measure `ρ`, with the
measurable left inverse `Θ` off an `m`-null set. Suppose that the image of `m` under `Ψ` is
absolutely continuous with respect to `ρ`, and that, at each time `t ≥ 0` and off an `m`-null set,
`Ψ` carries the flow to the translation by `t • v`. Then the semigroup of the jump flow on `L¹(m)`
is strongly continuous. -/
theorem continuous_semigroup (hF : F.Nonsingular m) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] (ρ : Measure G)
    [ρ.IsAddHaarMeasure] {Ψ : E → G} {Θ : G → E} (hΨ : Measurable Ψ) (hΘ : Measurable Θ) (v : G)
    (hac : m.map Ψ ≪ ρ) (hinv : ∀ᵐ z ∂m, Θ (Ψ z) = z)
    (hflow : ∀ t, 0 ≤ t → ∀ᵐ z ∂m, Ψ (F.flow t z) = Ψ z + t • v) (f : Lp ℝ 1 m) :
    Continuous fun t => semigroup hF t f := by
  have hker : (Kernel.deterministic Ψ hΨ) ∘ₘ m ≪ ρ := by
    rw [Measure.deterministic_comp_eq_map]
    exact hac
  -- the density in the coordinates `Ψ`
  obtain ⟨k, hk⟩ : ∃ k, k = (Kernel.deterministic Ψ hΨ).densityMap hker f := ⟨_, rfl⟩
  have hkey : ∀ (H : G → ℝ), Measurable H → (∀ x, |H x| ≤ 1) →
      ∫ x, H x * k x ∂ρ = ∫ z, H (Ψ z) * f z ∂m := by
    intro H hH hH1
    rw [hk, Kernel.integral_mul_densityMap _ hker f hH hH1]
    simp_rw [Kernel.integral_deterministic' hΨ hH.stronglyMeasurable]
  have hbound : ∀ t : ℝ≥0, ‖semigroup hF t f - f‖ ≤
      2 * 1 * (F.bound * t) * ‖f‖ + ‖(DomAddAct.mk (-((t : ℝ) • v)) +ᵥ k) - k‖ := by
    intro t
    refine L1.norm_le_of_forall_integral_mul_le _ fun h hh hM => ?_
    have hH : Measurable fun x => h (Θ x) := hh.comp hΘ
    have hH' : Measurable fun x => h (Θ (x + (t : ℝ) • v)) := hH.comp (by fun_prop)
    have i1 := L1.integrable_mul_of_abs_le (semigroup hF t f) hh hM
    have i2 := L1.integrable_mul_of_abs_le f hh hM
    have i3 : Integrable (fun z => F.expect h t z * f z) m :=
      (F.kernelAt t).integrable_integral_mul f hh hM
    have i4 : Integrable (fun z => h (F.flow t z) * f z) m :=
      L1.integrable_mul_of_abs_le f (hh.comp (by fun_prop)) fun z => hM _
    have i5 : ∀ g : Lp ℝ 1 ρ, Integrable (fun x => h (Θ x) * g x) ρ := fun g =>
      L1.integrable_mul_of_abs_le g hH fun x => hM _
    -- compare first with the motion without jumps, then with the initial density
    have e1 : ∫ y, h y * (semigroup hF t f - f : Lp ℝ 1 m) y ∂m =
        ∫ z, (F.expect h t z - h (F.flow t z)) * f z ∂m +
        (∫ z, h (F.flow t z) * f z ∂m - ∫ z, h z * f z ∂m) := by
      have e2 : ∫ y, h y * (semigroup hF t f - f : Lp ℝ 1 m) y ∂m =
          ∫ y, (h y * semigroup hF t f y - h y * f y) ∂m := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (semigroup hF t f) f] with y hy
        rw [hy, Pi.sub_apply, mul_sub]
      simp_rw [e2, sub_mul]
      rw [integral_sub i1 i2, integral_sub i3 i4, integral_mul_semigroup hF t f hh hM]
      ring
    have e3 : ∫ z, h (F.flow t z) * f z ∂m = ∫ z, h (Θ (Ψ z + (t : ℝ) • v)) * f z ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [hflow t t.2, (hF.flow t t.2).ae hinv] with z h1 h2
      rw [← h1, h2]
    have e4 : ∫ z, h z * f z ∂m = ∫ z, h (Θ (Ψ z)) * f z ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [hinv] with z h1
      rw [h1]
    have e5 : ∫ x, h (Θ (x + (t : ℝ) • v)) * k x ∂ρ =
        ∫ x, h (Θ x) * (DomAddAct.mk (-((t : ℝ) • v)) +ᵥ k : Lp ℝ 1 ρ) x ∂ρ := by
      rw [← integral_add_left_eq_self (fun x => h (Θ (x + (t : ℝ) • v)) * k x) (-((t : ℝ) • v))]
      refine integral_congr_ae ?_
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-((t : ℝ) • v))) k] with x hx
      rw [hx, neg_add_cancel_comm]
      simp
    have e6 : ∫ z, h (F.flow t z) * f z ∂m - ∫ z, h z * f z ∂m ≤
        ‖(DomAddAct.mk (-((t : ℝ) • v)) +ᵥ k) - k‖ := by
      rw [e3, e4, ← hkey _ hH' (fun x => hM _), ← hkey _ hH (fun x => hM _), e5,
        ← integral_sub (i5 _) (i5 _), L1.norm_eq_integral_norm]
      refine integral_mono_ae ((i5 _).sub (i5 _)) (L1.integrable_coeFn _).norm ?_
      filter_upwards [Lp.coeFn_sub (DomAddAct.mk (-((t : ℝ) • v)) +ᵥ k) k] with x hx
      rw [hx, Pi.sub_apply, ← mul_sub, Real.norm_eq_abs]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hM _)
    rw [e1]
    refine add_le_add ?_ e6
    rw [L1.norm_eq_integral_norm, ← integral_const_mul]
    refine integral_mono ((i3.sub i4).congr (ae_of_all _ fun z => (sub_mul _ _ _).symm))
      ((L1.integrable_coeFn f).norm.const_mul _) fun z => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (F.abs_expect_sub_le hh hM t.2 z) (abs_nonneg _)
  refine continuous_semigroup_of_tendsto_zero hF f ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have hcont : Continuous fun t : ℝ≥0 => 2 * 1 * (F.bound * t) * ‖f‖ +
      ‖(DomAddAct.mk (-((t : ℝ) • v)) +ᵥ k) - k‖ := by
    have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have h2 : Continuous fun t : ℝ≥0 => -((t : ℝ) • v) := by fun_prop
    have h1 : Continuous fun t : ℝ≥0 => DomAddAct.mk (-((t : ℝ) • v)) +ᵥ k :=
      (DomAddAct.continuous_mk.comp h2).vadd continuous_const
    fun_prop
  simpa using hcont.tendsto 0

/-! ### The forward equation -/

/-- **Kolmogorov forward equation in weak form.** Let `φ` be a bounded measurable function that is
continuous along each forward orbit and has there the derivative `D` at positive times, with `D`
bounded and measurable. The integral of `φ` against the density at time `t` is its integral against
the initial density plus the integral over `(0, t]` of the integral of
`D + rate * (φ ∘ jump - φ)` against the current density. -/
theorem integral_mul_semigroup_sub (hF : F.Nonsingular m) (f : Lp ℝ 1 m) {φ D : E → ℝ}
    (hφ : Measurable φ) (hD : Measurable D) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M) (hDM : ∀ z, |D z| ≤ M)
    (hcont : ∀ z, ContinuousOn (fun s => φ (F.flow s z)) (Ici 0))
    (hderiv : ∀ z, ∀ t, 0 < t → HasDerivAt (fun s => φ (F.flow s z)) (D (F.flow t z)) t)
    (t : ℝ≥0) :
    ∫ z, φ z * semigroup hF t f z ∂m - ∫ z, φ z * f z ∂m =
      ∫ s in Ioc 0 (t : ℝ), (∫ z, (D z + F.rate z * (φ (F.jump z) - φ z)) *
        semigroup hF s.toNNReal f z ∂m) := by
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : E → ℝ, ψ = fun y => D y + F.rate y * (φ (F.jump y) - φ y) := ⟨_, rfl⟩
  have hψ : Measurable ψ := by
    have := hφ.comp F.measurable_jump
    have := F.measurable_rate
    rw [hψdef]
    fun_prop
  have hψM : ∀ y, |ψ y| ≤ M + F.bound * (M + M) := fun y => by
    rw [hψdef]
    refine (abs_add_le _ _).trans (add_le_add (hDM y) ?_)
    rw [abs_mul, abs_of_nonneg (F.rate_nonneg y)]
    exact mul_le_mul (F.rate_le y) ((abs_sub _ _).trans (add_le_add (hφM _) (hφM _)))
      (abs_nonneg _) (F.bound_nonneg y)
  have h1 : ∀ z, F.expect φ t z * f z - φ z * f z =
      ∫ s in Ioc 0 (t : ℝ), F.expect ψ s z * f z := by
    intro z
    rw [F.expect_eq_add_integral hφ hD hφM hDM hcont hderiv t.coe_nonneg z, integral_mul_const,
      hψdef]
    ring
  have hint : Integrable (Function.uncurry fun (z : E) (s : ℝ) => F.expect ψ s z * f z)
      (m.prod (volume.restrict (Ioc 0 (t : ℝ)))) := by
    have h2 : Integrable (fun p : E × ℝ => f p.1 * (1 : ℝ))
        (m.prod (volume.restrict (Ioc 0 (t : ℝ)))) :=
      (L1.integrable_coeFn f).mul_prod (integrable_const 1)
    simp only [mul_one] at h2
    exact h2.bdd_mul (F.measurable_expect hψ measurable_snd measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => F.abs_expect_le hψM _ _)
  have hint' : Integrable (fun z => F.expect φ t z * f z) m :=
    (F.kernelAt t).integrable_integral_mul f hφ hφM
  rw [integral_mul_semigroup hF t f hφ hφM, ← integral_sub hint'
    (L1.integrable_mul_of_abs_le f hφ hφM)]
  simp_rw [h1]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have h3 := integral_mul_semigroup hF s.toNNReal f hψ hψM
  rw [Real.coe_toNNReal _ hs.1.le] at h3
  rw [← h3, hψdef]

end ProbabilityTheory.JumpFlow
