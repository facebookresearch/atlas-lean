/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.Cdc42BulkSurface
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conservation of total Cdc42 mass

Differentiating the integral of a function over a translated ball gives its boundary flux.
Differentiating the resulting flux formula in the radius shows that surface diffusion has
zero integral. Thus only the exchange flux remains, with opposite signs in the two compartments.

## References

* [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both classic
  and non-classic Turing instability* (Results, equations (1)–(3) and the mass balance following
  (3))][borgqvist2021polarisation].
-/

namespace WantedExt.Biology.Cdc42BulkSurfaceWanted

open Set Filter MeasureTheory Metric Domains.Biology.Dynamics.Cdc42BulkSurface
open scoped Topology RealInnerProductSpace

private noncomputable abbrev Direction := sphere (0 : Space) 1
private noncomputable abbrev area := (volume : Measure Space).toSphere

-- Polar integration when the ball meets each positive ray in an initial interval.
private lemma polar_ball {c : Space} {R : ℝ} {b : Direction → ℝ} (hb : ∀ y, 0 ≤ b y)
    (hray : ∀ y : Direction, ∀ r > 0, r • (y : Space) ∈ ball c R ↔ r < b y)
    {f : Space → ℝ} (hf : Continuous f) :
    (∫ x in ball c R, f x) =
      ∫ y : Direction, (∫ r in 0..b y, r ^ 2 * f (r • (y : Space))) ∂area := by
  let g := (ball c R).indicator f
  let e := homeomorphUnitSphereProd Space
  let H (p : Direction × Ioi (0 : ℝ)) := g ((e.symm p).val)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_ball).2
    ((hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
      ball_subset_closedBall)
  have hmp := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd.symm
    e.toMeasurableEquiv
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub] at hmp
  have hH : Integrable H (area.prod (Measure.volumeIoiPow 2)) := by
    have := hmp.integrable_comp_emb e.symm.measurableEmbedding (g := fun x => g x.val)
    exact this.mpr
      ((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
        hg.integrableOn)
  rw [← integral_indicator measurableSet_ball]
  change (∫ x, g x) = _
  rw [← restrict_compl_singleton (μ := volume) (0 : Space),
    ← integral_subtype_comap (measurableSet_singleton _).compl g]
  have hp := hmp.integral_comp e.symm.measurableEmbedding (fun x => g x.val)
  rw [← hp]
  change (∫ p, H p ∂area.prod (Measure.volumeIoiPow 2)) = _
  rw [integral_prod _ hH]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ r : Ioi (0 : ℝ), g (r.val • (y : Space)) ∂Measure.volumeIoiPow 2) = _
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r => Real.toNNReal (r ^ 2) • g (r • (y : Space)))]
  rw [intervalIntegral.integral_of_le (hb y), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioi_self : Ioo 0 (b y) ⊆ Ioi 0),
    ← integral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  by_cases h : r < b y <;>
    simp [g, Set.indicator, hr.out, hray y r hr, h, NNReal.smul_def, sq_nonneg]

-- Solve the quadratic inequality for the intersection of a ray with a translated ball.
private noncomputable def rayEnd (R : ℝ) (c : Space) (y : Direction) : ℝ :=
  ⟪(y : Space), c⟫ + √(R ^ 2 - ‖c‖ ^ 2 + ⟪(y : Space), c⟫ ^ 2)

private lemma rayEnd_spec {R : ℝ} {c : Space} (hc : ‖c‖ < R) (y : Direction) :
    0 < rayEnd R c y ∧ ∀ r > 0, r • (y : Space) ∈ ball c R ↔ r < rayEnd R c y := by
  let a := ⟪(y : Space), c⟫
  have hR := (norm_nonneg c).trans_lt hc
  have hd : a ^ 2 < R ^ 2 - ‖c‖ ^ 2 + a ^ 2 := by
    linarith [(sq_lt_sq₀ (norm_nonneg c) hR.le).2 hc]
  let d := √(R ^ 2 - ‖c‖ ^ 2 + a ^ 2)
  have hs : d ^ 2 = R ^ 2 - ‖c‖ ^ 2 + a ^ 2 := Real.sq_sqrt ((sq_nonneg a).trans hd.le)
  have hab : |a| < d := (sq_lt_sq₀ (abs_nonneg a) (show 0 ≤ d from Real.sqrt_nonneg _)).mp
    (by rwa [sq_abs, hs])
  change 0 < a + d ∧ _
  constructor
  · linarith [neg_abs_le a]
  intro r hr
  change dist _ _ < R ↔ r < a + d
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp y.property,
    mul_one, real_inner_smul_left]
  change r ^ 2 - 2 * (r * a) + ‖c‖ ^ 2 < R ^ 2 ↔ _
  have hlow : -d < r - a := by linarith [le_abs_self a]
  calc
    _ ↔ (r - a) ^ 2 < d ^ 2 := by rw [hs]; constructor <;> intro h <;> linarith only [h]
    _ ↔ |r - a| < d := by rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs]
    _ ↔ _ := by rw [abs_lt]; constructor <;> intro h <;> grind

-- Differentiate under a finite integral using joint continuity on a compact spatial set.
private lemma deriv_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s k : Set X} (hk : IsCompact k)
    (hs : MeasurableSet s) (hsk : s ⊆ k) (hm : μ s ≠ ⊤) {U : Set ℝ} {t : ℝ}
    (ht : U ∈ 𝓝 t) {f d : ℝ → X → ℝ} (hf : ContinuousOn f.uncurry (U ×ˢ k))
    (hd : ContinuousOn d.uncurry (U ×ˢ k))
    (h : ∀ u ∈ U, ∀ x ∈ k, HasDerivAt (fun z => f z x) (d u x) u) :
    HasDerivAt (fun z => ∫ x in s, f z x ∂μ) (∫ x in s, d t x ∂μ) t := by
  have he (p : ℝ × X) (hp : p ∈ U ×ˢ k) := (h p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hc : ContinuousOn (fun p : ℝ × X => fderiv ℝ (fun z => f z p.2) p.1) (U ×ˢ k) := by
    refine ContinuousOn.congr ?_ he
    exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn hd
  have H := hasFDerivAt_integral_of_continuousOn_fderiv ht hk hs hm hsk hf
    (fun x hx u hu => (h u hu x hx).differentiableAt.differentiableWithinAt) hc
  apply H.hasDerivAt.congr_deriv
  have hct : ContinuousOn (fun x => fderiv ℝ (fun z => f z x) t) k :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨mem_of_mem_nhds ht, hx⟩)
  have hi := hct.integrableOn_of_subset_isCompact hk hs hsk hm
  rw [ContinuousLinearMap.integral_apply (μ := μ.restrict s) hi]
  exact setIntegral_congr_fun hs fun x hx => (h t (mem_of_mem_nhds ht) x (hsk hx)).deriv

-- The radius and direction both vary, but only the upper endpoint is differentiated.
private lemma ray_primitive_deriv {f : Space → ℝ} (hf : Continuous f)
    {b : ℝ → Space → ℝ} {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hb : ContDiffOn ℝ 1 b.uncurry (U ×ˢ sphere 0 1)) {v : Direction → ℝ}
    (hv : ∀ y : Direction, HasDerivAt (fun u => b u y) (v y) t) :
    HasDerivAt (fun u => ∫ y : Direction, (∫ r in 0..b u y, r ^ 2 * f (r • (y : Space))) ∂area)
      (∫ y : Direction, b t y ^ 2 * f (b t y • (y : Space)) * v y ∂area) t := by
  let B (p : ℝ × Direction) := b p.1 p.2
  let D (p : ℝ × Direction) := fderiv ℝ (fun u => b u p.2) p.1 1
  have maps : MapsTo (fun p : ℝ × Direction => (p.1, (p.2 : Space))) (U ×ˢ univ)
      (U ×ˢ sphere 0 1) := fun p hp => ⟨hp.1, p.2.property⟩
  have hB : ContinuousOn B (U ×ˢ univ) := hb.continuousOn.comp (by fun_prop) maps
  have hD : ContinuousOn D (U ×ˢ univ) :=
    ((hb.fderiv_left (n := 0) hU).continuousOn.comp (by fun_prop) maps).clm_apply continuousOn_const
  have hbd (u) (hu : u ∈ U) (y : Direction) : HasDerivAt (fun z => b z y) (D (u, y)) u := by
    have hh : DifferentiableOn ℝ (fun z => b z y) U := hb.differentiableOn_one.comp
      (show DifferentiableOn ℝ (fun z : ℝ => (z, (y : Space))) U by fun_prop)
      (fun z hz => ⟨hz, y.property⟩)
    exact (hh.differentiableAt (hU.mem_nhds hu)).hasFDerivAt.hasDerivAt
  let P (p : Direction × ℝ) := ∫ r in 0..p.2, r ^ 2 * f (r • (p.1 : Space))
  have hP : Continuous P := intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun (y : Direction) r => r ^ 2 * f (r • (y : Space)))
    (by unfold Function.uncurry; fun_prop)
  have h := deriv_integral (μ := area) (s := univ) isCompact_univ MeasurableSet.univ
    Subset.rfl (measure_ne_top _ _) (hU.mem_nhds ht)
    (f := fun u y => P (y, b u y))
    (d := fun u y => B (u,y) ^ 2 * f (B (u,y) • (y : Space)) * D (u,y))
    (hP.comp_continuousOn (continuous_snd.continuousOn.prodMk hB))
    (by
      change ContinuousOn (fun p : ℝ × Direction => B p ^ 2 * f (B p • (p.2 : Space)) * D p) _
      fun_prop) (by
      intro u hu y _
      have hcont : Continuous (fun r : ℝ => r ^ 2 * f (r • (y : Space))) := by fun_prop
      exact (hcont.integral_hasStrictDerivAt 0 (b u y)).hasDerivAt.comp u (hbd u hu y))
  simp only [Measure.restrict_univ] at h
  apply h.congr_deriv
  exact integral_congr_ae (.of_forall fun y => congrArg (_ * ·) ((hbd t ht y).unique (hv y)))

-- Increasing the radius integrates the boundary values with the area factor R².
private lemma radius_deriv {f : Space → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun r => ∫ x in ball (0 : Space) r, f x)
      (R ^ 2 * ∫ y : Direction, f (R • (y : Space)) ∂area) R := by
  have h := ray_primitive_deriv hf (b := fun u _ => u) (U := Ioi 0) isOpen_Ioi hR
    (show ContDiffOn ℝ 1 Prod.fst _ from contDiff_fst.contDiffOn) (fun _ => hasDerivAt_id R)
  simp only [mul_one, integral_const_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hR] with r hr
  apply polar_ball (fun _ => hr.le) _ hf
  intro y s hs
  simp [Metric.mem_ball, norm_smul, abs_of_pos hs, mem_sphere_zero_iff_norm.mp y.property]

-- Translating the ball in direction v differentiates its radial endpoint by ⟪y,v⟫.
private lemma center_deriv {f : Space → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) (v : Space) :
    HasDerivAt (fun t : ℝ => ∫ x in ball (t • v) R, f x)
      (R ^ 2 * ∫ y : Direction, f (R • (y : Space)) * ⟪(y : Space), v⟫ ∂area) 0 := by
  let U := {t : ℝ | ‖t • v‖ < R}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ U := by simpa [U]
  let q (y : Space) := ⟪y, v⟫ ^ 2 - ‖v‖ ^ 2
  let b (t : ℝ) (y : Space) := t * ⟪y, v⟫ + √(R ^ 2 + t ^ 2 * q y)
  have hsq (t : ℝ) : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by simp [norm_smul, mul_pow]
  have hb (t) (y : Direction) : b t y = rayEnd R (t • v) y := by
    simp only [b, rayEnd, q, real_inner_smul_right, hsq]
    congr 2
    ring
  have hreg : ContDiffOn ℝ 1 b.uncurry (U ×ˢ sphere 0 1) := by
    have hinner : ContDiff ℝ 1 (fun p : ℝ × Space => ⟪p.2, v⟫) :=
      contDiff_snd.inner ℝ contDiff_const
    unfold b q Function.uncurry
    apply ContDiffOn.add (by fun_prop)
    apply ContDiffOn.sqrt (by fun_prop)
    intro ⟨t,y⟩ hp
    have ht : ‖t • v‖ < R := hp.1
    have hn := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
    rw [hsq] at hn
    dsimp
    nlinarith [sq_nonneg (t * ⟪y, v⟫)]
  have H := ray_primitive_deriv hf hU h0 hreg (v := fun y => ⟪(y : Space), v⟫) (by
    intro y
    have he := ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (q y)).const_add (R ^ 2)).sqrt
      (by simpa using (sq_pos_of_pos hR).ne')
    simpa [b, Pi.add_def] using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪(y : Space), v⟫).add he)
  simp only [b, zero_mul, zero_pow two_ne_zero, add_zero, zero_add, Real.sqrt_sq hR.le,
    mul_assoc, integral_const_mul] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds h0] with t ht
  apply polar_ball (b := fun y => b t y) _ _ hf
  · intro y
    rw [hb]
    exact (rayEnd_spec ht y).1.le
  · intro y r hr
    rw [hb]
    exact (rayEnd_spec ht y).2 r hr

-- Differentiate the same translated integral on the fixed ball to get Green's formula.
private lemma integral_direction {f : Space → ℝ} (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 < R)
    (v : Space) : (∫ x in ball (0 : Space) R, fderiv ℝ f x v) =
      R ^ 2 * ∫ y : Direction, f (R • (y : Space)) * ⟪(y : Space), v⟫ ∂area := by
  have hdf := hf.continuous_fderiv (by decide)
  have h := deriv_integral (μ := volume) (isCompact_closedBall (0 : Space) R) measurableSet_ball
    ball_subset_closedBall measure_ball_lt_top.ne (t := (0 : ℝ)) (U := univ) univ_mem
    (f := fun t x => f (x + t • v)) (d := fun t x => fderiv ℝ f (x + t • v) v)
    (by have hfc := hf.continuous; unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop) (by
      intro t _ x _
      have hline : HasDerivAt (fun z : ℝ => x + z • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t hline)
  simp only [zero_smul, add_zero] at h
  apply h.unique
  apply (center_deriv hf.continuous hR v).congr_of_eventuallyEq
  filter_upwards with t
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self ((ball (t • v) R).indicator f) (t • v)]
  apply integral_congr_ae
  filter_upwards with x
  simp [Set.indicator, mem_ball, dist_eq_norm]

private lemma laplacian_trace (f : Space → ℝ) (x : Space) : Laplacian.laplacian f x =
    ∑ i, (fderiv ℝ (fderiv ℝ f) x ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      ((EuclideanSpace.basisFun (Fin 3) ℝ) i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [iteratedFDeriv_two_apply]

private lemma continuous_lap {f : Space → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Laplacian.laplacian f) := by
  have hh := (hf.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)
  simp_rw [show Laplacian.laplacian f = _ from funext (laplacian_trace f)]
  fun_prop

private lemma area_integrable {f : Direction → ℝ} (hf : Continuous f) : Integrable f area :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

-- Sum the directional identities in an orthonormal basis to recover the normal derivative.
private lemma integral_laplacian {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 < R) :
    (∫ x in ball (0 : Space) R, Laplacian.laplacian f x) =
      R ^ 2 * ∫ y : Direction, fderiv ℝ f (R • (y : Space)) y ∂area := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let g (i : Fin 3) (x : Space) := fderiv ℝ f x (e i)
  have hd := hf.fderiv_right (m := 1) (by decide)
  have hg (i) : ContDiff ℝ 1 (g i) := hd.clm_apply contDiff_const
  have htrace (x) : Laplacian.laplacian f x = ∑ i, fderiv ℝ (g i) x (e i) := by
    rw [laplacian_trace]
    apply Finset.sum_congr rfl
    intro i _
    have he := ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x
      (hd.differentiable (by decide) x).hasFDerivAt).fderiv
    change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (e i)) ∘ fderiv ℝ f) x (e i)
    rw [he]
    rfl
  simp_rw [htrace]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · simp_rw [integral_direction (hg _) hR, ← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with y
      have hy := congrArg (fderiv ℝ f (R • (y : Space))) (e.sum_repr (y : Space))
      simpa [g, OrthonormalBasis.repr_apply_apply, real_inner_comm (e _) _, mul_comm] using hy
    · intro i _
      apply area_integrable
      have hgc := (hg i).continuous
      fun_prop
  · have hc := ((hg i).continuous_fderiv (by decide)).clm_apply (continuous_const (y := e i))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) R)).mono_set
      ball_subset_closedBall

private lemma surface_on_ray {R : ℝ} (hR : R ≠ 0) (f : Space → ℝ) (y : Direction) :
    surfaceLaplacian R f (R • (y : Space)) = Laplacian.laplacian f (R • (y : Space)) -
      fderiv ℝ (fderiv ℝ f) (R • (y : Space)) y y - (2 / R) * fderiv ℝ f (R • (y : Space)) y := by
  simp [surfaceLaplacian, iteratedFDeriv_two_apply, smul_smul, hR]

private lemma continuous_surface {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    Continuous (surfaceLaplacian R f) := by
  have hl := continuous_lap hf
  have hd := hf.continuous_fderiv (by decide)
  have hh := (hf.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)
  unfold surfaceLaplacian
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

-- The radius derivative of Green's formula accounts for both normal terms in ΔΓ.
private lemma integral_surface {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 < R) :
    (∫ y : Direction, surfaceLaplacian R f (R • (y : Space)) ∂area) = 0 := by
  let n (r : ℝ) (y : Direction) := fderiv ℝ f (r • (y : Space)) y
  let nn (r : ℝ) (y : Direction) := fderiv ℝ (fderiv ℝ f) (r • (y : Space)) y y
  have hd := hf.fderiv_right (m := 1) (by decide)
  have hc := hd.continuous
  have hcc := hd.continuous_fderiv (by decide)
  have hn : Continuous n.uncurry := by unfold n Function.uncurry; fun_prop
  have hnn : Continuous nn.uncurry := by unfold nn Function.uncurry; fun_prop
  have h := deriv_integral (μ := area) (s := univ) isCompact_univ MeasurableSet.univ
    Subset.rfl (measure_ne_top _ _) (U := univ) (t := R) univ_mem
    hn.continuousOn hnn.continuousOn (by
      intro r _ y _
      have hr : HasDerivAt (fun s : ℝ => s • (y : Space)) (y : Space) r := by
        simpa using (hasDerivAt_id r).smul_const (y : Space)
      have he := (hd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r hr
      simpa [n, nn, Function.comp_def] using he.clm_apply (hasDerivAt_const r (y : Space)))
  simp only [Measure.restrict_univ] at h
  have hflux := ((hasDerivAt_id R).pow 2).mul h
  have hball := radius_deriv (continuous_lap hf) hR
  have heq := hball.unique (hflux.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hR) (fun r hr => integral_laplacian hf hr)))
  have hl := continuous_lap hf
  have hi : Integrable (fun y : Direction => Laplacian.laplacian f (R • (y : Space))) area :=
    area_integrable (by fun_prop)
  have hi' := area_integrable (hnn.uncurry_left R)
  have hi'' := area_integrable (hn.uncurry_left R)
  simp_rw [surface_on_ray hR.ne' f]
  change (∫ y : Direction, (Laplacian.laplacian f (R • (y : Space)) - nn R y) -
    (2 / R) * n R y ∂area) = 0
  rw [integral_sub (f := fun y : Direction => Laplacian.laplacian f (R • (y : Space)) - nn R y)
    (hi.sub hi') (hi''.const_mul (2 / R)), integral_sub hi hi', integral_const_mul]
  simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at heq
  field_simp [hR.ne']
  apply mul_left_cancel₀ hR.ne'
  linear_combination heq

-- The spatial parameter can range over the ball or over the unit sphere parametrizing its boundary.
private lemma time_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s k : Set X} (hk : IsCompact k) (hs : MeasurableSet s)
    (hsk : s ⊆ k) (hm : μ s ≠ ⊤) {p : X → Space} (hp : Continuous p) {T : Set ℝ} (hT : IsOpen T)
    {f : ℝ → Space → ℝ} (hf : ContDiffOn ℝ 2 f.uncurry (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T)
    {d : X → ℝ} (hd : ∀ x ∈ s, HasDerivAt (fun u => f u (p x)) (d x) t) :
    HasDerivAt (fun u => ∫ x in s, f u (p x) ∂μ) (∫ x in s, d x ∂μ) t := by
  let a (u : ℝ) (x : X) := fderiv ℝ (fun z => f z (p x)) u 1
  have maps : MapsTo (fun q : ℝ × X => (q.1, p q.2)) (T ×ˢ k) (T ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have ha : ContinuousOn a.uncurry (T ×ˢ k) :=
    ((hf.fderiv_left (n := 1) hT).continuousOn.comp (by fun_prop) maps).clm_apply continuousOn_const
  have h := deriv_integral hk hs hsk hm (hT.mem_nhds ht)
    (f := fun u x => f u (p x)) (hf.continuousOn.comp (by fun_prop) maps) ha (by
      intro u hu x _
      have hreg : DifferentiableOn ℝ (fun z => f z (p x)) T :=
        (hf.differentiableOn (by decide)).comp
          (show DifferentiableOn ℝ (fun z : ℝ => (z, p x)) T by fun_prop)
          (fun z hz => ⟨hz, mem_univ _⟩)
      exact (hreg.differentiableAt (hT.mem_nhds hu)).hasFDerivAt.hasDerivAt)
  exact h.congr_deriv (setIntegral_congr_fun hs fun x hx => (hd x hx).deriv)

private lemma space_slice {f : ℝ → Space → ℝ} {T : Set ℝ}
    (hf : ContDiffOn ℝ 2 f.uncurry (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) : ContDiff ℝ 2 (f t) :=
  contDiffOn_univ.mp (hf.comp (show ContDiffOn ℝ 2 (fun x : Space => (t, x)) univ by fun_prop)
    (fun x _ => ⟨ht, mem_univ _⟩))

/-- **Mass conservation in the bulk-surface Cdc42 model.** Mass conservation for the
bulk-surface Cdc42 model on the ball `Ω = {‖x‖ < R}` with membrane `Γ = {‖x‖ = R}`,
for arbitrary reaction terms `F(A,I)` and `Q(A,I,G)`.
The cytosolic species satisfies `∂t G = DG Δ G` and the outward-flux condition
`-DG ∇G · n = Q`; the membrane species satisfy `∂t A = F + DA ΔΓ A` and
`∂t I = -F + Q + DI ΔΓ I`. All three diffusion coefficients and the radius are
positive. The total bulk plus membrane mass has derivative zero at every time in
an open time set `T`.

This is the classical-solution formulation: `G`, `A`, and `I` are represented by
jointly `C²` ambient extensions on `T × ℝ³`, with only their bulk or membrane
restrictions entering the model. This sufficient regularity makes the mass integrals
finite and permits differentiation under them on the compact spatial closures.
No particular kinetics or unproved prerequisite is assumed. In particular, the
source's `F = k₂ I - k₋₂ A + k₃ A² I` and
`Q = k₁ G (kmax - (A + I)) - k₋₁ I` are instances.

Source: J. Borgqvist, A. Malik, C. Lundholm, A. Logg, P. Gerlee, and M. Cvijovic,
"Cell polarisation in a bulk-surface model can be driven by both classic and
non-classic Turing instability", npj Systems Biology and Applications 7, 13 (2021),
Results, "The reaction–diffusion model of Cdc42 activation", equations (1)–(3) and the
mass-conservation computation after (3);
https://doi.org/10.1038/s41540-021-00173-x. -/
public theorem totalMass_hasDerivAt_zero
    (R DG DA DI : ℝ) (hR : 0 < R)
    (hDG : 0 < DG) (hDA : 0 < DA) (hDI : 0 < DI)
    (T : Set ℝ) (hT : IsOpen T)
    (G A I : ℝ → Space → ℝ)
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (T ×ˢ Set.univ))
    (hA : ContDiffOn ℝ 2 (Function.uncurry A) (T ×ˢ Set.univ))
    (hI : ContDiffOn ℝ 2 (Function.uncurry I) (T ×ˢ Set.univ))
    (F : ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ → ℝ)
    (hBulk : ∀ t ∈ T, ∀ x ∈ Metric.ball (0 : Space) R,
      HasDerivAt (fun s => G s x) (DG * Laplacian.laplacian (G t) x) t)
    (hFlux : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) R,
      -DG * fderiv ℝ (G t) x (R⁻¹ • x) = Q (A t x) (I t x) (G t x))
    (hActive : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) R,
      HasDerivAt (fun s => A s x)
        (F (A t x) (I t x) + DA * surfaceLaplacian R (A t) x) t)
    (hInactive : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) R,
      HasDerivAt (fun s => I s x)
        (-F (A t x) (I t x) + Q (A t x) (I t x) (G t x) +
          DI * surfaceLaplacian R (I t) x) t) :
    ∀ t ∈ T, HasDerivAt (totalMass R G A I) 0 t := by
  intro t ht
  let p (y : Direction) := R • (y : Space)
  have hp : Continuous p := by unfold p; fun_prop
  have hs (y : Direction) : p y ∈ sphere (0 : Space) R := by
    simp [p, norm_smul, abs_of_pos hR, mem_sphere_zero_iff_norm.mp y.2]
  have bulk := time_integral (μ := volume) (isCompact_closedBall (0 : Space) R) measurableSet_ball
    ball_subset_closedBall measure_ball_lt_top.ne continuous_id hT hG ht (hBulk t ht)
  let a (y : Direction) := surfaceLaplacian R (A t) (p y)
  let i (y : Direction) := surfaceLaplacian R (I t) (p y)
  let n (y : Direction) := fderiv ℝ (G t) (p y) y
  have membrane := time_integral (μ := area) (s := univ) isCompact_univ MeasurableSet.univ
    Subset.rfl (measure_ne_top _ _) hp hT (f := fun u x => A u x + I u x) (hA.add hI) ht
    (d := fun y => DA * a y + DI * i y - DG * n y) (by
      intro y _
      apply ((hActive t ht _ (hs y)).fun_add (hInactive t ht _ (hs y))).congr_deriv
      rw [← hFlux t ht _ (hs y)]
      simp only [p, n, a, i, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      ring)
  simp only [Measure.restrict_univ] at membrane
  have ha : Integrable (fun y => DA * a y) area := (integrable_const_mul_iff hDA.ne'.isUnit _).2
    (area_integrable ((continuous_surface (space_slice hA ht) R).comp hp))
  have hi : Integrable (fun y => DI * i y) area := (integrable_const_mul_iff hDI.ne'.isUnit _).2
    (area_integrable ((continuous_surface (space_slice hI ht) R).comp hp))
  have hn : Integrable (fun y => DG * n y) area := (integrable_const_mul_iff hDG.ne'.isUnit _).2
    (area_integrable ((((space_slice hG ht).continuous_fderiv (by decide)).comp hp).clm_apply
      continuous_subtype_val))
  apply (bulk.fun_add (membrane.const_mul (R ^ 2))).congr_deriv
  rw [integral_sub (f := fun y => DA * a y + DI * i y) (ha.add hi) hn, integral_add ha hi]
  simp only [integral_const_mul, integral_laplacian (space_slice hG ht) hR,
    a, i, p, integral_surface (space_slice hA ht) hR, integral_surface (space_slice hI ht) hR,
    mul_zero, add_zero, zero_sub, n]
  ring

end WantedExt.Biology.Cdc42BulkSurfaceWanted
