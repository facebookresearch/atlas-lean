/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.Loewner.Defs
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import MathlibExt.Analysis.Complex.Loewner.CapacityNonneg
import MathlibExt.Analysis.Complex.Loewner.LoewnerMaximal
import MathlibExt.Analysis.Complex.SchwarzRigidity
import MathlibExt.Probability.BrownianMotion.CanonicalBrownianLaw
import MathlibExt.Probability.GaussianCharFunModulus

/-!
# Schramm's characterization of chordal SLE

Almost surely the compact hulls `K_t` increase, `D_t = ℍ \ K_t`, and the supplied total maps
`g ω t` solve the maximal Loewner equation on `D_t` with a continuous driver starting at zero and
normalization `g_t(z) = z + 2t/z + o(1/z)` at infinity on the whole plane, not just on `D_t`.
With measurable hull-distance and driver coordinates, scale invariance and the domain Markov
property of the hull law determine a unique `κ ≥ 0` and a chordal SLE on a probability extension.

## References

* [O. Schramm, *Scaling limits of loop-erased random walks and uniform spanning trees*
  (§4, Propositions 4.1–4.2)][schramm2000scaling].
* [G. F. Lawler, *Conformally Invariant Processes in the Plane*
  (Chapter 6, §6.1) (not read; unverified)][lawler2005conformally].
* [W. Werner, *Random planar curves and Schramm–Loewner evolutions*
  (§1.3 for radial background; §1.5 for the chordal case)][werner2004random].
-/

open Set Filter Complex UpperHalfPlane MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ComplexConjugate

namespace StatMech.SLE

@[expose] public section

/-- Distance coordinates of a hull process: `(t, z) ↦ Metric.infEDist z (K t)`. -/
noncomputable def schrammHullCoordinates {T : Type*} (K : T → Set ℂ) :
    T → ℂ → ℝ≥0∞ :=
  fun t z => Metric.infEDist z (K t)

/-- The future hull after removing the past, applying the Loewner map, and recentering. -/
def schrammMappedFutureHull (K : ℝ≥0 → Set ℂ) (W : ℝ → ℝ)
    (g : ℝ → ℂ → ℂ) (s t : ℝ≥0) : Set ℂ :=
  (fun z => g s z - (W s : ℂ)) '' (K (s + t) \ K s)

end

noncomputable section

-- Hulls are relatively closed in the open half-plane, not necessarily closed in ℂ.
private theorem memHull_iff {K : Set ℂ} (hK : IsCompactHull K) (z : ℂ) :
    z ∈ K ↔ z ∈ upperHalfPlaneSet ∧ Metric.infEDist z K = 0 := by
  refine ⟨fun hz => ⟨hK.subset hz, Metric.infEDist_zero_of_mem hz⟩, ?_⟩
  rintro ⟨hz, hd⟩
  obtain ⟨C, hC, h⟩ := hK.relClosed
  have hsub : K ⊆ C := h ▸ inter_subset_left
  exact h.symm ▸ ⟨closure_minimal hsub hC (Metric.mem_closure_iff_infEDist_zero.mpr hd), hz⟩

private theorem domain_canonical {W D g} (h : SatisfiesMaximalLoewnerEquation W D g)
    {t : ℝ} (ht : 0 ≤ t) : D t = loewnerUnswallowedDomain W t :=
  (h.domain_eq ht).trans (loewnerUnswallowedDomain_eq_setOf_hasLoewnerForwardExtension ht).symm

private theorem map_canonical {W D g} (h : SatisfiesMaximalLoewnerEquation W D g)
    {t : ℝ} (ht : 0 ≤ t) : EqOn (g t) (loewnerMaximalMaps W t) (D t) := by
  intro z hz
  obtain ⟨hzH, T, hT, γ, hγ⟩ := (show HasLoewnerForwardExtension W z t by
    simp only [h.domain_eq ht, mem_ofPred_eq] at hz; exact hz)
  let T' := (t + T) / 2
  have ht' : t < T' := by dsimp [T']; linarith
  have h'T : T' < T := by dsimp [T']; linarith
  have hsD (s : ℝ) (hs : s ∈ Icc 0 T') : z ∈ D s := by
    rw [h.domain_eq hs.1]; exact ⟨hzH, T, hs.2.trans_lt h'T, γ, hγ⟩
  have hz0 : z ∈ D 0 := h.domain_zero.symm ▸ hzH
  let f : LoewnerForwardSolution W z T' := {
    curve := fun s => g s z
    initial := h.maps_zero hz0
    deriv := by
      intro s hs
      rcases hs.1.eq_or_lt with he | hp
      · subst s; exact (h.hasDerivWithinAt_zero hz0).mono fun _ hx => hx.1
      · exact (h.isLoewnerSolutionAt hp (hsD s hs)).hasDerivWithinAt
    upper := fun s hs => (h.bijOn hs.1).mapsTo (hsD s hs) }
  exact (loewnerMaximalCurve_eq_forwardSolution (ht.trans_lt ht') f ⟨ht, ht'⟩).symm

open Metric
private noncomputable abbrev disk := ball (0 : ℂ) 1
private noncomputable def chart (a z : ℂ) := (z - a) / (z - conj a)
private noncomputable def unchart (a u : ℂ) := (a - conj a * u) / (1 - u)

private lemma coord_ne {z a : ℂ} (hz : z ∈ upperHalfPlaneSet) (ha : a ∈ upperHalfPlaneSet) :
    z - conj a ≠ 0 := by
  rw [mem_upperHalfPlane] at hz ha
  intro h
  have := congrArg Complex.im (sub_eq_zero.mp h)
  simp at this; linarith

private lemma chart_maps {a : ℂ} (ha : a ∈ upperHalfPlaneSet) : MapsTo (chart a) upperHalfPlaneSet
    disk := by
  intro z hz
  rw [mem_ball_zero_iff, chart, norm_div, div_lt_one (norm_pos_iff.mpr (coord_ne hz ha)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  rw [mem_upperHalfPlane] at hz ha
  nlinarith [mul_pos hz ha]

private lemma disk_ne {u : ℂ} (hu : u ∈ disk) : 1 - u ≠ 0 := by
  rintro h; have := (sub_eq_zero.mp h).symm; subst u; simp [disk] at hu

private lemma unchart_maps {a : ℂ} (ha : a ∈ upperHalfPlaneSet) : MapsTo (unchart a) disk
    upperHalfPlaneSet := by
  intro u hu
  have h : normSq u < 1 := by
    rw [← Complex.sq_norm]
    have hlt := mem_ball_zero_iff.mp hu
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + ‖u‖ by positivity)]
  rw [mem_upperHalfPlane, unchart, div_im, ← sub_div]
  apply div_pos _ (normSq_pos.mpr (disk_ne hu))
  simp only [sub_re, sub_im, one_re, one_im, mul_im, mul_re, conj_im, conj_re]
  rw [normSq_apply] at h
  rw [mem_upperHalfPlane] at ha
  nlinarith [mul_pos ha (sub_pos.mpr h)]

private lemma unchart_chart {a z : ℂ} (ha : a ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) :
    unchart a (chart a z) = z := by
  rw [unchart, div_eq_iff (disk_ne (chart_maps ha hz)), chart]; field_simp [coord_ne hz ha]; ring

private lemma chart_unchart {a u : ℂ} (ha : a ∈ upperHalfPlaneSet) (hu : u ∈ disk) :
    chart a (unchart a u) = u := by
  rw [chart, div_eq_iff (coord_ne (unchart_maps ha hu) ha), unchart]; field_simp [disk_ne hu]; ring

private lemma chart_holo {a : ℂ} (ha : a ∈ upperHalfPlaneSet) : DifferentiableOn ℂ
    (chart a) upperHalfPlaneSet :=
  (differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _) fun _ hz => coord_ne hz ha

private lemma unchart_holo (a : ℂ) : DifferentiableOn ℂ (unchart a) disk :=
  ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).div
    ((differentiableOn_const _).sub differentiableOn_id) fun _ hu => disk_ne hu

-- A pointed disk uniformization. Two such charts on the same domain differ by a rotation.
private structure ChartOn (U : Set ℂ) (a : ℂ) where
  f : ℂ → ℂ
  inv : ℂ → ℂ
  f_maps : MapsTo f U disk
  inv_maps : MapsTo inv disk U
  left : LeftInvOn inv f U
  right : RightInvOn inv f disk
  holo : DifferentiableOn ℂ f U
  holo_inv : DifferentiableOn ℂ inv disk
  zero : f a = 0

private theorem chart_rotate {U : Set ℂ} {a : ℂ} (ha : a ∈ U) (p q : ChartOn U a) :
    ∃ c : ℂ, ∀ z ∈ U, q.f z = c * p.f z := by
  have zm (p q : ChartOn U a) : (q.f ∘ p.inv) 0 = 0 := by
    rw [Function.comp_apply, show p.inv 0 = a by rw [← p.zero, p.left ha], q.zero]
  have dm (p q : ChartOn U a) := q.holo.comp p.holo_inv p.inv_maps
  have mp (p q : ChartOn U a) := q.f_maps.comp p.inv_maps
  have leN (p q : ChartOn U a) {w : ℂ} (hw : w ∈ disk) : ‖(q.f ∘ p.inv) w‖ ≤ ‖w‖ :=
    Complex.norm_le_norm_of_mapsTo_ball (dm p q) ((mp p q).mono_right ball_subset_closedBall)
        (zm p q)
      (mem_ball_zero_iff.mp hw)
  let w := (1 / 2 : ℂ)
  have hw : w ∈ disk := by norm_num [w, disk, norm_div]
  have hne : w ≠ 0 := by norm_num [w]
  have hle := leN q p (mp p q hw)
  simp only [Function.comp_apply, q.left (p.inv_maps hw), p.right hw] at hle
  obtain ⟨c, _, hc⟩ := MathlibExt.Analysis.Complex.SchwarzRigidity.schwarz_rigidity
    (dm p q) (mp p q) (zm p q) (Or.inr ⟨w, hw, hne, le_antisymm (leN p q hw) hle⟩)
  exact ⟨c, fun z hz => by simpa only [Function.comp_apply, p.left hz] using hc _ (p.f_maps hz)⟩

private noncomputable def chainChart {W D g} (h : SatisfiesMaximalLoewnerEquation W D g)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ D t) : ChartOn (D t) z := by
  let F := loewnerMaximalMaps W t
  let J := loewnerMaximalMapsInverse h.continuous_driving ht
  let a := F z
  have e := domain_canonical h ht
  have hm : MapsTo F (D t) upperHalfPlaneSet := e ▸ (loewnerMaximalMaps_bijOn_upperHalfPlane
      h.continuous_driving ht).mapsTo
  have hj : MapsTo J upperHalfPlaneSet (D t) := e ▸ fun _ hy => loewnerMaximalMapsInverse_mem
      h.continuous_driving ht hy
  have hA : a ∈ upperHalfPlaneSet := hm hz
  have hL {x} (hx : x ∈ D t) : J (F x) = x :=
    (eq_loewnerMaximalMapsInverse_of_mapsTo h.continuous_driving ht (e ▸ hx) (hm hx) rfl).symm
  have hR {y} (hy : y ∈ upperHalfPlaneSet) : F (J y) = y := loewnerMaximalMaps_inverse
      h.continuous_driving ht hy
  have hJ : DifferentiableOn ℂ J upperHalfPlaneSet := by
    intro y hy
    obtain ⟨c, hc, hd⟩ := exists_loewnerMaximalMaps_hasDerivAt_ne_zero h.continuous_driving ht
        (e ▸ hj hy)
    exact (hd.of_local_left_inverse (continuousAt_loewnerMaximalMapsInverse h.continuous_driving ht
        hy) hc
      (Filter.mem_of_superset (isOpen_upperHalfPlaneSet.mem_nhds hy) (fun u hu =>
          hR hu))).differentiableAt.differentiableWithinAt
  exact {
    f := chart a ∘ F, inv := J ∘ unchart a
    f_maps := (chart_maps hA).comp hm, inv_maps := hj.comp (unchart_maps hA)
    left := fun x hx => by simp only [Function.comp_apply, unchart_chart hA (hm hx), hL hx]
    right := fun u hu => by simp only [Function.comp_apply, hR (unchart_maps hA hu), chart_unchart
        hA hu]
    holo := (chart_holo hA).comp (e ▸ loewnerMaximalMaps_differentiableOn h.continuous_driving ht)
        hm
    holo_inv := hJ.comp (unchart_holo a) (unchart_maps hA)
    zero := by simp [Function.comp_apply, a, chart] }

private lemma chart_asymptotic (a : ℂ) {f : ℂ → ℂ}
    (hf : Tendsto (fun z => f z - z) (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z => chart a (f z)) (cocompact ℂ) (𝓝 1) ∧
    Tendsto (fun z => z * (1 - chart a (f z))) (cocompact ℂ) (𝓝 (a - conj a)) := by
  let d := fun z => f z - conj a
  have hd : Tendsto d (cocompact ℂ) (cocompact ℂ) := by
    simpa [d, Function.comp_def, sub_eq_add_neg] using
      (tendsto_translate_cocompact (-conj a)).comp (tendsto_cocompact_of_sub hf)
  have he : ∀ᶠ z in cocompact ℂ, 1 - chart a (f z) = (a - conj a) / d z := by
    filter_upwards [hd.eventually eventually_ne_zero_cocompact] with z hz
    change f z - conj a ≠ 0 at hz
    simp only [chart, d]; field_simp; ring
  have hi : Tendsto (fun z => (d z)⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_cocompact.comp hd
  have hs : Tendsto (fun z => 1 - chart a (f z)) (cocompact ℂ) (𝓝 0) := by
    have h₀ : Tendsto (fun z => (a - conj a) / d z) (cocompact ℂ) (𝓝 0) := by
      simpa [div_eq_mul_inv] using hi.const_mul (a - conj a)
    exact h₀.congr' (Filter.EventuallyEq.symm he)
  constructor
  · simpa using hs.const_sub 1
  · have hD : Tendsto (fun z => d z / z) (cocompact ℂ) (𝓝 1) := by
      simpa [d, sub_div, div_eq_mul_inv, sub_mul] using (tendsto_div_self_cocompact hf).sub
        (tendsto_inv_cocompact.const_mul (conj a))
    have hr : Tendsto (fun z => z / d z) (cocompact ℂ) (𝓝 1) := by
      simpa only [inv_div, inv_one] using hD.inv₀ one_ne_zero
    apply (show Tendsto (fun z => (a - conj a) * (z / d z)) _ (𝓝 (a - conj a)) by
      simpa using hr.const_mul (a - conj a)).congr'
    filter_upwards [he] with z hz; rw [hz]; ring

-- The limit of the charts at infinity fixes their rotation. Comparing their first-order
-- terms and using the vanishing displacement identifies the base points in the half-plane.
private lemma same_anchor {f g : ℂ → ℂ} {a b c : ℂ} {U : Set ℂ}
    (ha : a ∈ upperHalfPlaneSet) (hfU : MapsTo f U upperHalfPlaneSet) (hgU : MapsTo g U
        upperHalfPlaneSet)
    (hb : b ∈ upperHalfPlaneSet)
    (hf : Tendsto (fun z => f z - z) (cocompact ℂ) (𝓝 0))
    (hg : Tendsto (fun z => g z - z) (cocompact ℂ) (𝓝 0))
    (hU : ∀ᶠ y : ℝ in atTop, Complex.I * (y : ℂ) ∈ U)
    (he : ∀ z ∈ U, chart b (g z) = c * chart a (f z)) : a = b := by
  let L := cocompact ℂ ⊓ 𝓟 U
  have hi : Tendsto (fun y : ℝ => Complex.I * (y : ℂ)) atTop L :=
    by simpa only [inf_idem] using tendsto_imagRay_cocompact.inf (tendsto_principal.mpr hU)
  have hL : L.NeBot := hi.neBot
  have h₁ : L ≤ cocompact ℂ := inf_le_left
  have h₂ : ∀ᶠ z in L, z ∈ U := (show L ≤ 𝓟 U from inf_le_right) (show U ∈ 𝓟 U from Subset.rfl)
  obtain ⟨hfa, hfa'⟩ := chart_asymptotic a hf
  obtain ⟨hgb, hgb'⟩ := chart_asymptotic b hg
  have hrot : (fun z => chart b (g z)) =ᶠ[L] fun z => c * chart a (f z) := h₂.mono he
  have hc := tendsto_nhds_unique_of_eventuallyEq (hgb.mono_left h₁) ((hfa.mono_left h₁).const_mul
      c) hrot
  rw [mul_one] at hc; subst c
  simp only [one_mul] at hrot
  have hab : a - conj a = b - conj b := tendsto_nhds_unique_of_eventuallyEq
    (hfa'.mono_left h₁) (hgb'.mono_left h₁) (hrot.symm.mono fun z hz => by simp only [hz])
  have hfg : (fun z => f z - g z) =ᶠ[L] fun _ => a - b := by
    filter_upwards [h₂, hrot] with z hz h
    have H := (div_eq_div_iff (coord_ne (hgU hz) hb) (coord_ne (hfU hz) ha)).mp h
    apply mul_left_cancel₀ (coord_ne ha ha)
    linear_combination -H + (f z - a) * hab
  have hv : Tendsto (fun z => f z - g z) L (𝓝 0) := by
    simpa using ((hf.sub hg).mono_left h₁)
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq hv tendsto_const_nhds hfg).symm

private theorem rotate_common {U V : Set ℂ} (h : U = V) {a : ℂ} (ha : a ∈ U)
    (p : ChartOn U a) (q : ChartOn V a) : ∃ c : ℂ, ∀ z ∈ U, q.f z = c * p.f z := by
  subst V; exact chart_rotate ha p q



private abbrev Paths (S : ℝ≥0) := C(Icc (0 : ℝ) S, ℝ)
private def extW {S : ℝ≥0} (x : Paths S) (t : ℝ) := x (projIcc (0 : ℝ) (S : ℝ) S.coe_nonneg t)
private lemma extW_cont {S : ℝ≥0} (x : Paths S) : Continuous (extW x) :=
  x.continuous.comp continuous_projIcc

private def clip (a : ℝ) (z : ℂ) : ℂ := ⟨z.re, max z.im a⟩
private lemma clip_lipschitz (a : ℝ) : LipschitzWith 2 (clip a) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  have hm := (lipschitzWith_max.dist_le_mul (x.im, a) (y.im, a))
  simp only [Prod.dist_eq, dist_self, NNReal.coe_one, one_mul, Real.dist_eq, max_eq_left
      (abs_nonneg (x.im - y.im))] at hm
  have h := Complex.norm_le_abs_re_add_abs_im (clip a x - clip a y)
  simp only [clip, sub_re, sub_im] at h
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  have hre := Complex.abs_re_le_norm (x - y)
  have him := Complex.abs_im_le_norm (x - y)
  simp only [sub_re, sub_im] at hre him
  dsimp only [clip] at ⊢
  linarith

-- Carry the driver as a constant component of the ODE state. Clipping the imaginary part
-- gives a globally Lipschitz field which agrees with the original field above the cutoff.
private def vf {S : ℝ≥0} (a : ℝ) (t : ℝ) (p : Paths S × ℂ) : Paths S × ℂ :=
  (0, loewnerField (fun _ => 0) t (clip a (p.2 - (extW p.1 t : ℂ))))

private lemma vf_lip (S : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    LipschitzWith ((2 / a ^ 2).toNNReal * 4) (vf (S := S) a t) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  let d := fun p : Paths S × ℂ => p.2 - (extW p.1 t : ℂ)
  have he : dist (d x) (d y) ≤ 2 * dist x y := by
    have h := dist_sub_sub_le x.2 (extW x.1 t : ℂ) y.2 (extW y.1 t : ℂ)
    rw [Complex.isometry_ofReal.dist_eq] at h
    have h' : dist (extW x.1 t) (extW y.1 t) ≤ dist x.1 y.1 := ContinuousMap.dist_apply_le_dist _
    have h₁ : dist x.1 y.1 ≤ dist x y := le_max_left _ _
    have h₂ : dist x.2 y.2 ≤ dist x y := le_max_right _ _
    dsimp only [d]; linarith
  have hmem (z : ℂ) : clip a z ∈ loewnerStrip a := by change a ≤ max z.im a; exact le_max_right _ _
  have h := (loewnerField_lipschitzOnWith (fun _ => 0) ha t).dist_le_mul (clip a (d x)) (hmem _)
      (clip a (d y)) (hmem _)
  have hc := (clip_lipschitz a).dist_le_mul (d x) (d y)
  simp only [NNReal.coe_ofNat] at hc
  change max (dist (0 : Paths S) 0) _ ≤ _
  rw [dist_self, max_eq_right dist_nonneg, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  linarith

private lemma vf_good {S : ℝ≥0} {a : ℝ} {t : ℝ} {p : Paths S × ℂ} (ha : a ≤ p.2.im) :
    vf a t p = (0, loewnerField (extW p.1) t p.2) := by
  have e : clip a (p.2 - (extW p.1 t : ℂ)) = p.2 - (extW p.1 t : ℂ) := by
    apply Complex.ext <;> simp [clip, max_eq_left ha]
  simp [vf, e, loewnerField]

private lemma pic {S : ℝ≥0} (p : Paths S × ℂ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    IsPicardLindelof (vf a) (tmin := 0) (tmax := t) ⟨0, le_rfl, ht⟩ p
      ((2 / a * t + 1).toNNReal) 1 (2 / a).toNNReal ((2 / a ^ 2).toNNReal * 4) := by
  constructor
  · intro u _; exact (vf_lip S ha u).lipschitzOnWith
  · intro x _
    have H : Continuous (fun u => clip a (x.2 - (extW x.1 u : ℂ))) :=
      (clip_lipschitz a).continuous.comp (continuous_const.sub (continuous_ofReal.comp
          (extW_cont x.1)))
    have ne (u : ℝ) : clip a (x.2 - (extW x.1 u : ℂ)) ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      change max _ a = 0 at hi
      linarith [le_max_right (x.2 - (extW x.1 u : ℂ)).im a]
    simpa [vf, loewnerField] using (continuous_const.prodMk (continuous_const.div H
        ne)).continuousOn (s := Icc 0 t)
  · intro u _ x _
    have hs : clip a (x.2 - (extW x.1 u : ℂ)) ∈ loewnerStrip a := by
      change a ≤ max _ a; exact le_max_right _ _
    change max ‖(0 : Paths S)‖ _ ≤ _
    rw [norm_zero, max_eq_right (norm_nonneg _), Real.coe_toNNReal _ (by positivity)]
    exact loewnerField_norm_le (fun _ => 0) ha u hs
  · simp [ht, Real.toNNReal_of_nonneg (by positivity : 0 ≤ 2 / a), Real.toNNReal_of_nonneg
        (by positivity : 0 ≤ 2 / a * t + 1)]

private lemma unique_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E}
    {k : ℝ≥0} (hv : ∀ s, LipschitzWith k (v s)) {f g : ℝ → E} {t : ℝ}
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (v s (f s)) (Icc 0 t) s)
    (hg : ∀ s ∈ Icc 0 t, HasDerivWithinAt g (v s (g s)) (Icc 0 t) s) (h0 : f 0 = g 0) :
    EqOn f g (Icc 0 t) := by
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (fun s _ =>
      (hv s).lipschitzOnWith)
    (fun s hs => (hf s hs).continuousWithinAt) _ (fun _ _ => mem_univ _)
    (fun s hs => (hg s hs).continuousWithinAt) _ (fun _ _ => mem_univ _) h0
  · intro s hs; exact (hf _ (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem
        hs)
  · intro s hs; exact (hg _ (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem
        hs)

private theorem domain_open_joint (S : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    IsOpen {p : Paths S × ℂ | p.2 ∈ loewnerUnswallowedDomain (extW p.1) t} := by
  rw [Metric.isOpen_iff]; intro p hp
  have hZ : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
  have hz := hp.1
  obtain ⟨T, haT, htT⟩ := (isBeforeLoewnerLifetime_iff_exists_admissible ht).mp hp.2
  let sol := (Classical.choice haT.2).restrict htT.le
  let a := (sol.curve t).im / 2
  have hap : 0 < a := half_pos (mem_upperHalfPlane.mp (sol.upper t (right_mem_Icc.mpr ht)))
  have hfloor {s} (hs : s ∈ Icc 0 t) : a + a ≤ (sol.curve s).im := by
    have h := sol.im_antitoneOn hs (right_mem_Icc.mpr ht) hs.2
    dsimp only [a]; linarith
  obtain ⟨flow, spec, C, hC⟩ := (pic p hap
      ht).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hpB : p ∈ closedBall p (1 : ℝ≥0) := mem_closedBall_self (by norm_num)
  let ref := fun s => (p.1, sol.curve s)
  have href : EqOn (flow p) ref (Icc 0 t) := by
    apply unique_on (vf_lip S hap) (spec p hpB).2
    · intro s hs
      rw [vf_good (show a ≤ (ref s).2.im by dsimp [ref]; linarith [hfloor hs])]
      exact (hasDerivWithinAt_const s _ p.1).prodMk (sol.deriv s hs)
    · rw [(spec p hpB).1]; simp [ref, sol.initial]
  let r := min 1 (a / ((C : ℝ) + 1))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hap (by positivity))
  refine ⟨r, hr, ?_⟩
  intro q hq
  have hdist : dist q p < r := mem_ball.mp hq
  have hqB : q ∈ closedBall p (1 : ℝ≥0) := mem_closedBall.mpr (hdist.le.trans (min_le_left ..))
  obtain ⟨h0, hf⟩ := spec q hqB
  have hfst : EqOn (fun s => (flow q s).1) (fun _ => q.1) (Icc 0 t) := by
    apply unique_on (v := fun _ _ => 0) (fun _ => LipschitzWith.const _) (fun s hs => (hf s hs).fst)
      (fun s _ => hasDerivWithinAt_const s _ _) (by rw [h0])
  have hsnd s (hs : s ∈ Icc 0 t) : a ≤ (flow q s).2.im := by
    have hmul : (↑C + 1) * dist q p < a := by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < (C : ℝ) + 1)).mp (hdist.trans_le
          (min_le_right ..))
    have hbd := (hC s hs).dist_le_mul q hqB p hpB
    rw [href hs] at hbd
    have hsbd : dist (flow q s).2 (sol.curve s) ≤ dist (flow q s) (ref s) := le_max_right _ _
    have hi := Complex.abs_im_le_norm ((flow q s).2 - sol.curve s)
    rw [← dist_eq_norm, sub_im] at hi
    linarith [(abs_le.mp (hi.trans hsbd)).1, hfloor hs, dist_nonneg (x := q) (y := p)]
  have upper s (hs : s ∈ Icc 0 t) := mem_upperHalfPlane.mpr (hap.trans_le (hsnd s hs))
  have init : (flow q 0).2 = q.2 := congrArg Prod.snd h0
  refine mem_loewnerUnswallowedDomain_of_forwardSolution (extW_cont q.1) ht (init ▸ upper 0 hZ) {
    curve := fun s => (flow q s).2
    initial := init
    deriv := ?_
    upper := upper }
  intro s hs
  have d : HasDerivWithinAt (fun u => (flow q u).2) (vf a s (flow q s)).2 (Icc 0 t) s :=
    (ContinuousLinearMap.snd ℝ (Paths S) ℂ).hasFDerivAt.comp_hasDerivWithinAt s (hf s hs)
  rw [vf_good (hsnd s hs)] at d
  simpa only [hfst hs] using d

private lemma hitCompact_closed (S : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) {A : Set ℂ} (hA : IsCompact A) :
    IsClosed {w : Paths S | ∃ z ∈ A, z ∉ loewnerUnswallowedDomain (extW w) t} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  have H : ∀ z ∈ A, z ∈ loewnerUnswallowedDomain (extW w) t := by
    simpa using hw
  have h := hA.eventually_forall_of_forall_eventually (x₀ := w) (P := fun x y =>
      y ∈ loewnerUnswallowedDomain (extW x) t)
    (fun z hz => (domain_open_joint S ht).mem_nhds (H z hz))
  filter_upwards [h] with x hx; simpa using hx

-- Test strict distance sublevels on a compact exhaustion of the open ball intersected with ℍ.
private lemma coord_measurable (S : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    @Measurable (Paths S) ℝ≥0∞ (borel _) _ (fun w => infEDist z (loewnerSwallowedSet
        (extW w) t)) := by
  let : MeasurableSpace (Paths S) := borel _
  have : BorelSpace (Paths S) := ⟨rfl⟩
  apply measurable_of_Iio; intro r
  let U := UpperHalfPlane.upperHalfPlaneSet ∩ {x : ℂ | edist z x < r}
  have ho : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet.inter (isOpen_lt
      (by fun_prop) continuous_const)
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  obtain ⟨A, hA, hcov⟩ := (isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance
      : SigmaCompactSpace U))
  have he : (fun w : Paths S => infEDist z (loewnerSwallowedSet (extW w) t)) ⁻¹' Iio r =
      ⋃ i, {w | ∃ x ∈ A i, x ∉ loewnerUnswallowedDomain (extW w) t} := by
    ext w; change infEDist _ _ < _ ↔ _
    rw [infEDist_lt_iff, mem_iUnion]; constructor
    · rintro ⟨x, hx, hd⟩
      have hu : x ∈ U := ⟨hx.1, hd⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ hu : x ∈ ⋃ i, A i)
      exact ⟨i, x, hi, hx.2⟩
    · rintro ⟨i, x, hx, hd⟩
      have hu : x ∈ U := hcov ▸ mem_iUnion_of_mem i hx
      exact ⟨x, ⟨hu.1, hd⟩, hu.2⟩
  rw [he]; exact MeasurableSet.iUnion fun i => (hitCompact_closed S ht (hA i)).measurableSet

private def ray (y : ℝ) : ℂ := Complex.I * (y : ℂ)
-- Extend the displacement on the positive imaginary ray radially, just for taking limits.
private def fill (f : ℂ → ℂ) (z : ℂ) := (f (ray ‖z‖) - ray ‖z‖) + z
private lemma fill_ray {f : ℂ → ℂ} {y : ℝ} (hy : 0 ≤ y) : fill f (ray y) = f (ray y) := by
  simp [fill, ray, abs_of_nonneg hy]

private lemma ray_normal {W D g} (h : SatisfiesMaximalLoewnerEquation W D g) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun y => g t (ray y) - ray y) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun y : ℝ => 4 * t / y)
  · filter_upwards [eventually_gt_atTop (4 * (t + 1))] with y hy
    have hy0 : 0 < y := by linarith
    have him : (ray y).im = y := by simp [ray]
    have htY : t < (ray y).im ^ 2 / 8 := by rw [him]; nlinarith [sq_nonneg (y - 2)]
    have hip : 0 < (ray y).im := by rwa [him]
    obtain ⟨u, hu0, hud, hus⟩ := loewner_local_existence_strip_explicit h.continuous_driving hip
    let sol : LoewnerForwardSolution W (ray y) ((ray y).im ^ 2 / 8) := ⟨u, hu0, hud,
      fun s hs => loewnerStrip_subset_upperHalfPlane (by rw [him]; positivity) (hus s hs)⟩
    have hd : ray y ∈ D t := (domain_canonical h ht).symm ▸
      mem_loewnerUnswallowedDomain_of_lt_im_sq_div_eight h.continuous_driving ht
          (mem_upperHalfPlane.mpr hip) htY
    rw [map_canonical h ht hd]
    change ‖loewnerMaximalCurve W (ray y) t - ray y‖ ≤ _
    rw [loewnerMaximalCurve_eq_forwardSolution (ht.trans_lt htY) sol ⟨ht, htY⟩]
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hud
      (fun s hs => loewnerField_norm_le W (half_pos hip) s (hus s (Ico_subset_Icc_self hs)))
      t ⟨ht, htY.le⟩
    change ‖u t - ray y‖ ≤ _; rw [hu0, him, sub_zero] at H
    convert H using 1; ring
  · exact tendsto_const_nhds.div_atTop tendsto_id

private theorem map_unique_normal {W W' D D' g g'} (h : SatisfiesMaximalLoewnerEquation W D g)
    (h' : SatisfiesMaximalLoewnerEquation W' D' g') {t : ℝ} (ht : 0 ≤ t)
    (hN : Tendsto (fun y => g t (ray y) - ray y) atTop (𝓝 0))
    (hd : D t = D' t) : EqOn (g t) (g' t) (D t) := by
  intro z hz
  have hz' := hd ▸ hz
  obtain ⟨c, hh⟩ := rotate_common hd hz (chainChart h ht hz) (chainChart h' ht hz')
  let U := {x : ℂ | ∃ y : ℝ, 0 ≤ y ∧ ray y = x ∧ x ∈ D t}
  have maps {f : ℂ → ℂ} (H : MapsTo f (D t) upperHalfPlaneSet) : MapsTo
      (fill f) U upperHalfPlaneSet := by
    rintro _ ⟨y, hy, rfl, hx⟩; rw [fill_ray hy]; exact H hx
  have normFill {f : ℂ → ℂ} (H : Tendsto (fun y => f (ray y) - ray y) atTop (𝓝 0)) :
      Tendsto (fun z => fill f z - z) (cocompact ℂ) (𝓝 0) := by
    simpa [fill, Function.comp_def] using H.comp tendsto_norm_cocompact_atTop
  apply same_anchor ((h.bijOn ht).mapsTo hz) (maps (h.bijOn ht).mapsTo) (maps (hd ▸
      (h'.bijOn ht).mapsTo))
    ((h'.bijOn ht).mapsTo hz') (normFill hN) (normFill (ray_normal h' ht)) (c := c)
  · filter_upwards [eventually_gt_atTop (4 * (t + 1))] with y hy
    refine ⟨y, by linarith, rfl, ?_⟩
    rw [domain_canonical h ht]; apply mem_loewnerUnswallowedDomain_of_lt_im_sq_div_eight
        h.continuous_driving ht
    · simpa only [mem_upperHalfPlane, I_mul_im, ofReal_re] using (by linarith : 0 < y)
    · simp only [I_mul_im, ofReal_re]; nlinarith [sq_nonneg (y - 2)]
  · rintro _ ⟨y, hy, rfl, hx⟩; rw [fill_ray hy, fill_ray hy]
    simpa only [map_canonical h ht hx, map_canonical h' ht (hd ▸ hx),
      map_canonical h ht hz, map_canonical h' ht hz', chainChart, Function.comp_apply] using hh
          (ray y) hx


private theorem driver_from_countable_history {W W' D D' g g'}
    (h : SatisfiesMaximalLoewnerEquation W D g) (h' : SatisfiesMaximalLoewnerEquation W' D' g')
    {K K' : ℝ≥0 → Set ℂ} (hK : ∀ t, IsCompactHull (K t)) (hK' : ∀ t, IsCompactHull (K' t))
    (hd : ∀ t : ℝ≥0, D t = upperHalfPlaneSet \ K t) (hd' : ∀ t : ℝ≥0, D' t = upperHalfPlaneSet \ K'
        t)
    (hzero : W 0 = W' 0) {S : ℝ≥0} {τ : ℕ → Icc (0 : ℝ) S} {p : ℕ → ℂ}
    (ht : DenseRange τ) (hp : DenseRange p)
    (hcoord : ∀ i j, Metric.infEDist (p j) (K ⟨τ i, (τ i).2.1⟩) =
      Metric.infEDist (p j) (K' ⟨τ i, (τ i).2.1⟩)) : ∀ u ∈ Icc (0 : ℝ) (S : ℝ), W u = W' u := by
  obtain hs | hs := eq_or_lt_of_le S.coe_nonneg
  · intro u hu; have hu0 : u = 0 := by linarith [hu.1, hu.2]
    simpa only [hu0] using hzero
  let z : ℂ := Complex.I * (((4 * ((S : ℝ) + 1)) : ℝ) : ℂ)
  have hzD {w d f} (l : SatisfiesMaximalLoewnerEquation w d f) {t : ℝ} (hT : t ∈ Icc 0
      (S : ℝ)) : z ∈ d t := by
    rw [domain_canonical l hT.1]
    apply mem_loewnerUnswallowedDomain_of_lt_im_sq_div_eight l.continuous_driving hT.1
    · change 0 < z.im; simp only [z, I_mul_im, ofReal_re]; positivity
    · simp only [z, I_mul_im, ofReal_re]; nlinarith [S.coe_nonneg, hT.2, sq_nonneg (S : ℝ)]
  have derivOn {w d f} (l : SatisfiesMaximalLoewnerEquation w d f) {t : ℝ} (hT : t ∈ Icc 0
      (S : ℝ)) :
      HasDerivWithinAt (fun r => f r z) (loewnerField w t (f t z)) (Icc 0 (S : ℝ)) t := by
    rcases hT.1.eq_or_lt with e | ep
    · subst t; exact (l.hasDerivWithinAt_zero (hzD l hT)).mono fun _ hx => hx.1
    · exact (l.isLoewnerSolutionAt ep (hzD l hT)).hasDerivWithinAt
  have eqmaps (i : ℕ) : g (τ i) z = g' (τ i) z := by
    let t : ℝ≥0 := ⟨τ i, (τ i).2.1⟩
    have hh : (fun x => Metric.infEDist x (K t)) = (fun x => Metric.infEDist x (K' t)) :=
      hp.equalizer Metric.continuous_infEDist Metric.continuous_infEDist (funext (hcoord i))
    have dk : D t = D' t := by
      rw [hd t, hd' t]; congr 1; ext x
      rw [memHull_iff (hK t), memHull_iff (hK' t), congrFun hh x]
    exact map_unique_normal h h' t.coe_nonneg (ray_normal h t.coe_nonneg) dk (hzD h (τ i).2)
  have cont {w d f} (l : SatisfiesMaximalLoewnerEquation w d f) :
      Continuous (fun t : Icc 0 (S : ℝ) => f t.val z) :=
    continuousOn_iff_continuous_domRestrict.mp fun _ hT => (derivOn l hT).continuousWithinAt
  have same := ht.equalizer (cont h) (cont h') (funext eqmaps)
  have eqAt {t : ℝ} (hT : t ∈ Icc 0 (S : ℝ)) : g t z = g' t z := congrFun same ⟨t, hT⟩
  intro r hST
  have u := uniqueDiffOn_Icc hs _ hST
  have deriv' : HasDerivWithinAt (fun r => g r z) _ (Icc 0 (S : ℝ)) r :=
    (derivOn h' hST).congr (fun _ hr => eqAt hr) (eqAt hST)
  have e := ((derivOn h hST).derivWithin u).symm.trans (deriv'.derivWithin u)
  simpa only [loewnerField_apply, eqAt hST, div_eq_mul_inv, mul_right_inj' (two_ne_zero : (2 : ℂ) ≠
      0),
    inv_inj, sub_right_inj, ofReal_inj] using e

private abbrev Grid := ℕ → ℕ → ℝ≥0∞
private def times (S : ℝ≥0) : ℕ → Icc (0 : ℝ) S :=
  have : Nonempty (Icc (0 : ℝ) S) := ⟨⟨0, le_rfl, S.coe_nonneg⟩⟩
  TopologicalSpace.denseSeq _
private lemma dense_times (S : ℝ≥0) : DenseRange (times S) := by
  have : Nonempty (Icc (0 : ℝ) S) := ⟨⟨0, le_rfl, S.coe_nonneg⟩⟩
  exact TopologicalSpace.denseRange_denseSeq _
private def gridCode {S : ℝ≥0} (w : Paths S) : ℝ × Grid :=
  (extW w 0, fun i j => infEDist (TopologicalSpace.denseSeq ℂ j)
    (loewnerSwallowedSet (extW w) (times S i)))

local instance instPathMeas (S : ℝ≥0) : MeasurableSpace (Paths S) := borel _
local instance instPathBorel (S : ℝ≥0) : BorelSpace (Paths S) := ⟨rfl⟩

-- Lusin–Souslin gives a measurable inverse to the countable observations paired with the
-- initial driver value.
private lemma gridEmbedding (S : ℝ≥0) : MeasurableEmbedding (@gridCode S) := by
  apply Measurable.measurableEmbedding
  · apply Measurable.prodMk
    · exact (continuous_eval_const _).measurable
    · apply Measurable.of_eval; intro i; apply Measurable.of_eval; intro j
      exact coord_measurable S (times S i).2.1 _
  · intro x y he
    have ha w := loewnerMaximalMaps_satisfiesMaximalLoewnerEquation (extW_cont (S := S) w)
    have hk w (u : ℝ≥0) := loewnerSwallowedSet_isCompactHull (extW_cont (S := S) w) u.coe_nonneg
    have hd w (u : ℝ≥0) := (upperHalfPlane_diff_loewnerSwallowedSet (extW (S := S) w) (u : ℝ)).symm
    have eqW := driver_from_countable_history (ha x) (ha y) (hk x) (hk y) (hd x) (hd y)
      (congrArg Prod.fst he) (dense_times S) (TopologicalSpace.denseRange_denseSeq ℂ)
      (fun i j => congrFun (congrFun (congrArg Prod.snd he) i) j)
    apply ContinuousMap.ext; intro t
    simpa only [extW, projIcc_val] using eqW t t.2

private lemma repr_domain {W : ℝ → ℝ} (hw : Continuous W) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} :
    z ∈ loewnerUnswallowedDomain W t ↔ Nonempty (LoewnerForwardSolution W z t) := by
  refine ⟨fun hz => ?_, fun ⟨g⟩ => ?_⟩
  · obtain ⟨T, ha, hT⟩ := (isBeforeLoewnerLifetime_iff_exists_admissible ht).mp hz.2
    exact ⟨(Classical.choice ha.2).restrict hT.le⟩
  · have hz : z ∈ upperHalfPlaneSet := g.initial ▸ g.upper 0 (left_mem_Icc.mpr ht)
    exact mem_loewnerUnswallowedDomain_of_forwardSolution hw ht hz g

private lemma hull_congr {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V) {t : ℝ}
    (ht : 0 ≤ t) (h : EqOn W V (Icc 0 t)) : loewnerSwallowedSet W t = loewnerSwallowedSet V t := by
  have fwd {w v : ℝ → ℝ} (H : EqOn w v (Icc 0 t)) {z : ℂ} (s : LoewnerForwardSolution w z t) :
      Nonempty (LoewnerForwardSolution v z t) := by
    refine ⟨⟨s.curve, s.initial, ?_, s.upper⟩⟩
    intro r hr; simpa only [loewnerField, H hr] using s.deriv r hr
  unfold loewnerSwallowedSet; congr 1; ext z
  exact (repr_domain hW ht).trans ((Iff.intro (Nonempty.elim · (fwd h)) (Nonempty.elim ·
      (fwd h.symm))).trans (repr_domain hV ht).symm)

private def readGrid (S : ℝ≥0) (c : Grid) :=
  (gridEmbedding S).invFun (0, c) ⟨S, right_mem_Icc.mpr S.coe_nonneg⟩
private lemma readGrid_meas (S : ℝ≥0) : Measurable (readGrid S) :=
  (continuous_eval_const _).measurable.comp ((gridEmbedding S).measurable_invFun.comp
    (measurable_const.prodMk measurable_id))
private def readAt (S : ℝ≥0) (c : ℝ≥0 → ℂ → ℝ≥0∞) :=
  readGrid S (fun i j => c ⟨times S i, (times S i).2.1⟩ (TopologicalSpace.denseSeq ℂ j))
private lemma readAt_meas (S : ℝ≥0) : Measurable (readAt S) := by
  apply (readGrid_meas S).comp
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
private lemma readAt_eq (W : ℝ → ℝ) (hw : Continuous W) (h0 : W 0 = 0) (S : ℝ≥0) :
    readAt S (schrammHullCoordinates fun t : ℝ≥0 => loewnerSwallowedSet W t) = W S := by
  let x : Paths S := ⟨fun u => W u.val, hw.comp continuous_subtype_val⟩
  have e {r : ℝ} (hr : r ∈ Icc 0 (S : ℝ)) : extW x r = W r := by
    simp [extW, x, projIcc_of_mem _ hr]
  have ex : extW x 0 = 0 := (e (left_mem_Icc.mpr S.coe_nonneg)).trans h0
  have eqK (i : ℕ) : loewnerSwallowedSet W (times S i) = loewnerSwallowedSet (extW x) (times S i) :=
    hull_congr hw (extW_cont x) (times S i).2.1 fun r hr => (e ⟨hr.1, hr.2.trans
        (times S i).2.2⟩).symm
  change readGrid S (fun i j => infEDist (TopologicalSpace.denseSeq ℂ j) (loewnerSwallowedSet W
      (times S i))) = _
  simp_rw [eqK]
  change (gridEmbedding S).invFun (0, (gridCode x).2) _ = _
  rw [show ((0 : ℝ), (gridCode x).2) = gridCode x by exact Prod.ext ex.symm rfl,
    (gridEmbedding S).leftInverse_invFun x]; rfl

private lemma eq_canonical_hull {K : ℝ≥0 → Set ℂ} {W D g} (h : SatisfiesMaximalLoewnerEquation W D
    g)
    (hK : ∀ t, IsCompactHull (K t)) (hI : Monotone K)
    (hD : ∀ t : ℝ≥0, D t = upperHalfPlaneSet \ K t) (t : ℝ≥0) :
    K t = loewnerSwallowedSet W t := by
  have de : D t = loewnerUnswallowedDomain W t := by
    ext z; constructor
    · intro hz
      have survives {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) : z ∈ D s := by
        have H : z ∈ upperHalfPlaneSet \ K t := hD t ▸ hz
        rw [show D s = _ from hD ⟨s, hs.1⟩]; exact ⟨H.1, fun Hs => H.2 (hI (show (⟨s, hs.1⟩ : ℝ≥0)
            ≤ t from hs.2) Hs)⟩
      have hz0 := survives (left_mem_Icc.mpr t.coe_nonneg)
      apply (repr_domain h.continuous_driving t.coe_nonneg).mpr
      refine ⟨⟨fun s => g s z, h.maps_zero hz0, ?_, fun s hs => (h.bijOn hs.1).mapsTo
          (survives hs)⟩⟩
      intro s hs; rcases hs.1.eq_or_lt with e | e
      · subst s; exact (h.hasDerivWithinAt_zero hz0).mono fun _ hu => hu.1
      · exact (h.isLoewnerSolutionAt e (survives hs)).hasDerivWithinAt
    · exact fun hz => (domain_canonical h t.coe_nonneg).symm ▸ hz
  unfold loewnerSwallowedSet; rw [← de, hD]
  ext z; by_cases hz : z ∈ upperHalfPlaneSet
  · simp [hz]
  · simpa [hz] using (fun H => hz ((hK t).subset H) : z ∉ K t)


private def move (r b : ℝ) (z : ℂ) := (r : ℂ) * z + b
private lemma move_upper {r : ℝ} (hr : 0 < r) (b : ℝ) {z : ℂ} : move r b z ∈ upperHalfPlaneSet ↔ z
    ∈ upperHalfPlaneSet := by
  simp [move, hr]

private lemma move_sol {W V : ℝ → ℝ} {r b t T : ℝ} (hr : 0 < r) (hT : T = r ^ 2 * t)
    (hv : ∀ u, V (r ^ 2 * u) = r * W u + b) {z : ℂ} (s : LoewnerForwardSolution W z t) :
    Nonempty (LoewnerForwardSolution V (move r b z) T) := by
  subst T
  have hr0 : r ≠ 0 := hr.ne'
  have hq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hm : MapsTo (fun u : ℝ => u / r ^ 2) (Icc 0 (r ^ 2 * t)) (Icc 0 t) :=
    fun u hu => ⟨div_nonneg hu.1 hq.le, (div_le_iff₀ hq).mpr (mul_comm t _ ▸ hu.2)⟩
  refine ⟨{ curve := fun u => move r b (s.curve (u / r ^ 2))
            initial := by simp [s.initial]
            upper := fun u hu => (move_upper hr b).mpr (s.upper _ (hm hu))
            deriv := ?_ }⟩
  intro u hu
  have hi : HasDerivWithinAt (fun x : ℝ => x / r ^ 2) (1 / r ^ 2) (Icc 0 (r ^ 2 * t)) u :=
    ((hasDerivAt_id u).div_const (r ^ 2)).hasDerivWithinAt
  have d := (((s.deriv _ (hm hu)).scomp u hi hm).const_mul (r : ℂ)).add_const (b : ℂ)
  have hVu : V u = r * W (u / r ^ 2) + b := by
    exact (congrArg V (show u = r ^ 2 * (u / r ^ 2) by field_simp)).trans (hv (u / r ^ 2))
  convert d using 1
  · rfl
  · simp only [move, loewnerField_apply, hVu, ofReal_add, ofReal_mul, Complex.real_smul,
      ofReal_div, ofReal_one, ofReal_pow];
    rw [show (r : ℂ) * s.curve (u / r ^ 2) + b - (↑r * ↑(W (u / r ^ 2)) + b) =
      (r : ℂ) * (s.curve (u / r ^ 2) - W (u / r ^ 2)) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]; field_simp [hr0]

private lemma hull_move {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {r : ℝ} (hr : 0 < r) (b : ℝ) (hv : ∀ u, V (r ^ 2 * u) = r * W u + b) {t : ℝ} (ht : 0 ≤ t) :
    loewnerSwallowedSet V (r ^ 2 * t) = move r b '' loewnerSwallowedSet W t := by
  let b' := -b / r
  have hri := inv_pos.mpr hr
  have hri0 : r ≠ 0 := hr.ne'
  have hiV (u : ℝ) : W (r⁻¹ ^ 2 * u) = r⁻¹ * V u + b' := by
    have he := hv (r⁻¹ ^ 2 * u); rw [show r ^ 2 * (r⁻¹ ^ 2 * u) = u by field_simp] at he
    rw [he]; dsimp [b']; field_simp; ring
  have hm₁ (z : ℂ) : move r⁻¹ b' (move r b z) = z := by
    dsimp [move, b']; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hri0]; ring
  have hm₂ (z : ℂ) : move r b (move r⁻¹ b' z) = z := by
    dsimp [move, b']; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hri0]; ring
  have ht' : 0 ≤ r ^ 2 * t := by positivity
  have eqU {x : ℂ} : move r b x ∈ loewnerUnswallowedDomain V (r ^ 2 * t) ↔ x ∈
      loewnerUnswallowedDomain W t := by
    rw [repr_domain hW ht, repr_domain hV ht']; constructor
    · rintro ⟨f⟩; exact hm₁ x ▸ move_sol hri (show t = r⁻¹ ^ 2 * (r ^ 2 * t) by field_simp) hiV f
    · exact fun ⟨f⟩ => move_sol hr rfl hv f
  have eqH {x : ℂ} : move r b x ∈ loewnerSwallowedSet V (r ^ 2 * t) ↔ x ∈ loewnerSwallowedSet W
      t := by
    simp only [loewnerSwallowedSet, Set.mem_sdiff, move_upper hr, eqU]
  ext z; constructor
  · intro hz; refine ⟨_, eqH.mp ?_, hm₂ z⟩; rwa [hm₂]
  · rintro ⟨w, hw, rfl⟩; exact eqH.mpr hw

private def shiftW (W : ℝ → ℝ) (s : ℝ) (u : ℝ) := W (s + u) - W s
private lemma shift_cont {W} (hW : Continuous W) (s : ℝ) : Continuous (shiftW W s) :=
  (hW.comp (continuous_const.add continuous_id)).sub continuous_const
private abbrev kh (W : ℝ → ℝ) (s : ℝ≥0) := loewnerSwallowedSet W s
private lemma mapped_eq {K : ℝ≥0 → Set ℂ} {W D g} (h : SatisfiesMaximalLoewnerEquation W D g)
    (he : ∀ t, K t = kh W t) (s t : ℝ≥0) (hc : HasHalfPlaneCapacity (g s) (2 * s)) :
    schrammMappedFutureHull K W g s t = kh (shiftW W s) t := by
  unfold schrammMappedFutureHull
  let A := fun z => loewnerMaximalMaps W s z
  let V := fun u : ℝ => W (s + u)
  have hV : Continuous V := h.continuous_driving.comp (continuous_const.add continuous_id)
  have eg := loewnerUnswallowedDomain_add_eq W s.coe_nonneg t.coe_nonneg
  have es : K (s + t) \ K s = loewnerUnswallowedDomain W s \ (A ⁻¹' loewnerUnswallowedDomain V
      t) := by
    rw [he, he]; ext z
    simp only [kh, loewnerSwallowedSet, NNReal.coe_add, eg, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_preimage]
    have hup : z ∈ loewnerUnswallowedDomain W s → z ∈ upperHalfPlaneSet := fun hz => hz.1
    change (_ ∧ ¬(_ ∧ A z ∈ loewnerUnswallowedDomain V t)) ∧ ¬(_ ∧ _) ↔ _; tauto
  have imageA : A '' (K (s + t) \ K s) = kh V t := by
    rw [es, Set.image_sdiff_preimage]; unfold kh loewnerSwallowedSet
    rw [show A '' loewnerUnswallowedDomain W s = upperHalfPlaneSet from
      (loewnerMaximalMaps_bijOn_upperHalfPlane h.continuous_driving s.coe_nonneg).image_eq]
  have hmv := hull_move hV (shift_cont h.continuous_driving s) (r := 1) zero_lt_one (-W s)
    (fun u => by simp [shiftW, V, sub_eq_add_neg]) t.coe_nonneg
  simp only [one_pow, one_mul] at hmv
  change A '' (K (s + t) \ K s) = loewnerSwallowedSet V t at imageA
  rw [show kh (shiftW W s) t = _ from hmv, ← imageA, image_image]
  apply image_congr; intro z hz
  have hd : z ∈ D s := (domain_canonical h s.coe_nonneg).symm ▸ (es ▸ hz).1
  have eqMap := map_unique_normal h (loewnerMaximalMaps_satisfiesMaximalLoewnerEquation
      h.continuous_driving)
    s.coe_nonneg (hc.1.comp tendsto_imagRay_cocompact) (domain_canonical h s.coe_nonneg)
  simp [move, sub_eq_add_neg, A, eqMap hd]

private lemma read_path_meas : Measurable (fun c : ℝ≥0 → ℂ → ℝ≥0∞ => fun t => readAt t c) :=
  Measurable.of_eval readAt_meas
private lemma read_path {W} (hW : Continuous W) (h0 : W 0 = 0) :
    (fun t => readAt t (schrammHullCoordinates (kh W))) = (fun t : ℝ≥0 => W t) :=
  funext (readAt_eq W hW h0)

private def readHistory (s : ℝ≥0) (c : Iic s → ℂ → ℝ≥0∞) (t : Iic s) :=
  readGrid t.val (fun i j => c ⟨⟨times t.val i, (times t.val i).2.1⟩, (times t.val i).2.2.trans t.2⟩
    (TopologicalSpace.denseSeq ℂ j))
private lemma readHistory_meas (s : ℝ≥0) : Measurable (readHistory s) := by
  apply Measurable.of_eval; intro t; apply (readGrid_meas t.val).comp
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => (measurable_pi_apply _).comp
      (measurable_pi_apply _)
private lemma read_history {W} (hW : Continuous W) (h0 : W 0 = 0) (s : ℝ≥0) :
    readHistory s (schrammHullCoordinates fun t : Iic s => kh W t) = (fun t : Iic s => W t.val) :=
  funext fun t => readAt_eq W hW h0 t.val

private lemma id_congr {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    {μ : Measure A} {ν : Measure B} {f f' : A → E} {g g' : B → E}
    (h : IdentDistrib f g μ ν) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[ν] g') : IdentDistrib f' g' μ ν :=
  (IdentDistrib.of_ae_eq h.aemeasurable_fst hf).symm.trans (h.trans (IdentDistrib.of_ae_eq
      h.aemeasurable_snd hg))
private abbrev HullObs := ℝ≥0 → ℂ → ℝ≥0∞
private def readAll (c : HullObs) (t : ℝ≥0) := readAt t c

-- Decode the future and the past separately: the past decoder only sees times through s.
private lemma driver_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Ω → ℝ≥0 → Set ℂ} {W : Ω → ℝ → ℝ} {D : Ω → ℝ → Set ℂ} {g : Ω → ℝ → ℂ → ℂ}
    (good : ∀ᵐ ω ∂P, SatisfiesMaximalLoewnerEquation (W ω) (D ω) (g ω) ∧ K ω = kh (W ω) ∧ W ω 0 = 0)
    (s : ℝ≥0) (cap : ∀ᵐ ω ∂P, HasHalfPlaneCapacity (g ω s) (2 * s))
    (law : IdentDistrib
      (fun ω => schrammHullCoordinates (schrammMappedFutureHull (K ω) (W ω) (g ω) s))
      (fun ω => schrammHullCoordinates (K ω)) P P)
    (ind : IndepFun (fun ω => schrammHullCoordinates (schrammMappedFutureHull (K ω) (W ω) (g ω) s))
      (fun ω => schrammHullCoordinates (fun u : Iic s => K ω u)) P) :
    IdentDistrib (fun ω (t : ℝ≥0) => W ω (s + t) - W ω s) (fun ω (t : ℝ≥0) => W ω t) P P ∧
    IndepFun (fun ω (t : ℝ≥0) => W ω (s + t) - W ω s) (fun ω (u : Iic s) => W ω u.val) P := by
  have e₁ : (fun ω => readAll
      (schrammHullCoordinates (schrammMappedFutureHull (K ω) (W ω) (g ω) s))) =ᵐ[P]
      (fun ω (t : ℝ≥0) => W ω (s + t) - W ω s) := by
    filter_upwards [good, cap] with ω H hc
    have he : schrammMappedFutureHull (K ω) (W ω) (g ω) s = kh (shiftW (W ω) s) :=
      funext fun t => mapped_eq H.1 (congrFun H.2.1) s t hc
    rw [he]; exact read_path (shift_cont H.1.continuous_driving s) (by simp [shiftW])
  have e₂ : (fun ω => readAll (schrammHullCoordinates (K ω))) =ᵐ[P] (fun ω (t : ℝ≥0) => W ω t) := by
    filter_upwards [good] with ω H; rw [H.2.1]; exact read_path H.1.continuous_driving H.2.2
  have e₃ : (fun ω => readHistory s (schrammHullCoordinates fun u : Iic s => K ω u)) =ᵐ[P]
      (fun ω (u : Iic s) => W ω u.val) := by
    filter_upwards [good] with ω H; rw [H.2.1]; exact read_history H.1.continuous_driving H.2.2 s
  exact ⟨id_congr (law.comp (u := readAll) read_path_meas) e₁ e₂,
    (ind.comp (φ := readAll) read_path_meas (readHistory_meas s)).congr e₁ e₃⟩

private lemma driver_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Ω → ℝ≥0 → Set ℂ} {W : Ω → ℝ → ℝ}
    (good : ∀ᵐ ω ∂P, Continuous (W ω) ∧ K ω = kh (W ω) ∧ W ω 0 = 0)
    (r : ℝ≥0) (hr : 0 < r)
    (law : IdentDistrib
      (fun ω => schrammHullCoordinates fun t => (fun z : ℂ => ((r : ℝ) : ℂ) * z) '' K ω t)
      (fun ω => schrammHullCoordinates fun t : ℝ≥0 => K ω (r ^ 2 * t)) P P) :
    IdentDistrib (fun ω (t : ℝ≥0) => W ω (r ^ 2 * t)) (fun ω (t : ℝ≥0) => (r : ℝ) * W ω t) P P := by
  let obs := fun (c : HullObs) => fun t : ℝ≥0 => readAt (r ^ 2 * t) (fun u => c (u / r ^ 2))
  have m : Measurable obs := by
    apply Measurable.of_eval; intro t; apply (readAt_meas _).comp
    exact Measurable.of_eval fun u => measurable_pi_apply _
  apply id_congr (law.comp m).symm
  · filter_upwards [good] with ω H; funext t
    change readAt _ (fun u => schrammHullCoordinates (fun s => K ω (r ^ 2 * s)) (u / r ^ 2)) = _
    have e (u : ℝ≥0) : r ^ 2 * (u / r ^ 2) = u := by field_simp [hr.ne']
    have ee : (fun u : ℝ≥0 => schrammHullCoordinates (fun s => K ω (r ^ 2 * s)) (u / r ^ 2)) =
        schrammHullCoordinates (K ω) := by
      funext u z; change infEDist z (K ω (r ^ 2 * (u / r ^ 2))) = infEDist z (K ω u); rw [e]
    rw [ee, H.2.1]; exact readAt_eq _ H.1 H.2.2 _
  · filter_upwards [good] with ω H; funext t
    let v := fun u : ℝ => (r : ℝ) * W ω (u / (r : ℝ) ^ 2)
    have hvr : 0 < (r : ℝ) := hr
    have hv : Continuous v := continuous_const.mul (H.1.comp (continuous_id.div_const _))
    have he (u : ℝ≥0) : (fun z : ℂ => ((r : ℝ) : ℂ) * z) '' K ω (u / r ^ 2) = kh v u := by
      have h := hull_move H.1 hv hvr 0 (fun x => by simp [v, field, hvr.ne']) (u / r ^ 2).coe_nonneg
      have eqtime : (r : ℝ) ^ 2 * ((u / r ^ 2 : ℝ≥0) : ℝ) = u := by push_cast; field_simp [hvr.ne']
      have hmove : move (r : ℝ) 0 = (fun z : ℂ => ((r : ℝ) : ℂ) * z) := by
        funext z; simp [move]
      rw [eqtime, hmove] at h
      simpa only [kh, H.2.1] using h.symm
    let scaled := fun s => (fun z : ℂ => ((r : ℝ) : ℂ) * z) '' K ω s
    change readAt _ (fun u => schrammHullCoordinates scaled (u / r ^ 2)) = _
    have eqObs : (fun u => schrammHullCoordinates scaled (u / r ^ 2)) =
        schrammHullCoordinates (kh v) := by
      funext u z; exact congrArg (infEDist z) (he u)
    rw [eqObs, readAt_eq v hv (by simp [v, H.2.2])]; simp [v, field, hvr.ne']

private theorem independent_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ}
    (past : ∀ s : ℝ≥0, IndepFun (fun ω t => X (s + t) ω - X s ω) (fun ω (u : Iic s) => X u ω) P) :
    HasIndepIncrements X P := by
  classical
  apply HasIndepIncrements.of_nat
  intro t ht _
  rw [iIndepFun_iff]; intro A E
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert k J hlt ih =>
    intro hE
    have hn : k ∉ J := fun hk => (hlt k hk).false
    have hj (j : ℕ) (hj : j ∈ J) := hE j (Finset.mem_insert_of_mem hj)
    have ei : (⋂ i ∈ insert k J, E i) = E k ∩ ⋂ i ∈ J, E i := by ext a; simp
    rw [Finset.prod_insert hn, ei, ← ih hj]
    let s := t k
    let hist := fun ω (u : Iic s) => X u ω
    let F := fun ω (u : ℝ≥0) => X (s + u) ω - X s ω
    have dec : (fun ω => X (t (k + 1)) ω - X (t k) ω) = (fun f : ℝ≥0 → ℝ => f (t (k + 1) - s)) ∘
        F := by
      funext ω; simp [F, s, add_tsub_cancel_of_le (ht (Nat.le_succ k))]
    apply (past s).meas_inter
    · let m := MeasurableSpace.comap F inferInstance
      have hmeas : @Measurable Ω ℝ m _ (fun ω => X (t (k + 1)) ω - X (t k) ω) := by
        rw [dec]; exact (measurable_pi_apply _).comp (comap_measurable F)
      exact hmeas.comap_le _ (hE k (Finset.mem_insert_self ..))
    · apply MeasurableSet.biInter J.countable_toSet; intro j hj'
      have h1 : t (j + 1) ≤ s := ht (hlt j hj')
      have h0 : t j ≤ s := ht (hlt j hj').le
      let m := MeasurableSpace.comap hist inferInstance
      have hmeas : @Measurable Ω ℝ m _ (fun ω => X (t (j + 1)) ω - X (t j) ω) := by
        let a : Iic s := ⟨t (j + 1), h1⟩
        let b : Iic s := ⟨t j, h0⟩
        have ma : Measurable (fun f : Iic s → ℝ => f a - f b) := (measurable_pi_apply a).sub
            (measurable_pi_apply b)
        exact ma.comp (comap_measurable hist)
      exact hmeas.comap_le _ (hj j hj')

private lemma exp_semigroup {f : ℝ≥0 → ℝ} (hf : Continuous f) (h₀ : f 0 = 1)
    (hadd : ∀ a b, f (a + b) = f a * f b) (t : ℝ≥0) :
    f t = Real.exp ((t : ℝ) * Real.log (f 1)) := by
  have hn (n : ℕ) (s : ℝ≥0) : f (n • s) = f s ^ n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  have hp (s : ℝ≥0) : 0 < f s := by
    have hlim := (hf.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat s)
    rw [h₀] at hlim
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < f (s / n) := hlim.eventually (isOpen_Ioi.mem_nhds
        (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one))
    obtain ⟨n, hnpos, hnval⟩ := ((eventually_gt_atTop (0 : ℕ)).and hpos).exists
    have hnreal : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
    have HE := hn n (s / n); rw [nsmul_eq_mul, show (n : ℝ≥0) * (s / n) = s by field_simp] at HE
    rw [HE]; exact pow_pos hnval n
  let L : ℝ≥0 →+ ℝ := {toFun := fun s => Real.log (f s), map_zero' := by simp [h₀],
                         map_add' := fun a b => by rw [hadd, Real.log_mul (hp _).ne' (hp _).ne'] }
  have hL : Continuous L := hf.log (fun s => (hp s).ne')
  have hsur : Function.Surjective Real.toNNReal := fun s => ⟨s, Real.toNNReal_coe⟩
  have hd : DenseRange (fun q : ℚ => Real.toNNReal (q : ℝ)) :=
    hsur.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have he : (fun s => L s) = (fun s : ℝ≥0 => (s : ℝ) * L 1) := by
    apply hd.equalizer hL (NNReal.continuous_coe.mul continuous_const)
    funext q; change L (Real.toNNReal (q : ℝ)) = Real.toNNReal (q : ℝ) * L 1
    by_cases hq : 0 ≤ q
    · let a : ℚ≥0 := ⟨q, hq⟩
      have e : Real.toNNReal (q : ℝ) = (a : ℝ≥0) := by
        apply NNReal.coe_injective; rw [Real.coe_toNNReal _ (by exact_mod_cast hq)]; norm_cast
      rw [e]; have hc : ((a : ℝ≥0) : ℝ) = (a : ℝ) := by simp [NNRat.cast_def]
      rw [hc]; simpa [smul_eq_mul] using map_nnratCast_smul L ℝ≥0 ℝ a (1 : ℝ≥0)
    · rw [Real.toNNReal_of_nonpos (by exact_mod_cast le_of_not_ge hq)]; simp
  rw [← Real.exp_log (hp t)]; exact congrArg Real.exp (congrFun he t)

private theorem marginal_one_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (m : ∀ t, Measurable (X t)) (h₀ : X 0 =ᵐ[P] fun _ => 0)
        (hi : HasIndepIncrements X P)
    (hstat : ∀ s t, IdentDistrib (fun ω => X (s + t) ω - X s ω) (X t) P P)
    (hsc : ∀ s : ℝ≥0, IdentDistrib (X s) (fun ω => (Real.sqrt s) * X 1 ω) P P) : HasGaussianLaw
        (X 1) P := by
  let μ := P.map (X 1)
  have hμ : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let f := fun s : ℝ≥0 => ‖charFun μ (Real.sqrt s)‖
  have cf (s : ℝ≥0) : charFun (P.map (X s)) 1 = charFun μ (Real.sqrt s) := by
    rw [(hsc s).map_eq, charFun_map_mul_comp (m 1).aemeasurable, mul_one]
  have hf : Continuous f := (continuous_charFun.comp (Real.continuous_sqrt.comp
      NNReal.continuous_coe)).norm
  have hzero : f 0 = 1 := by simp [f]
  have hadd (a b : ℝ≥0) : f (a + b) = f a * f b := by
    have hind := hi.indepFun_eval_sub (show (0 : ℝ≥0) ≤ a from zero_le) (show a ≤
        a + b from le_add_of_nonneg_right zero_le) h₀
    let Y := fun ω => X (a + b) ω - X a ω
    have he : X (a + b) = fun ω => X a ω + Y ω := by funext ω; simp [Y]
    have hc := hind.charFun_map_fun_add_eq_mul (m a).aemeasurable ((m (a + b)).sub
        (m a)).aemeasurable
    change charFun (P.map (fun ω => X a ω + Y ω)) = charFun (P.map (X a)) * charFun (P.map Y) at hc
    dsimp only [f]; rw [← cf, ← cf, ← cf, he, hc, Pi.mul_apply, norm_mul]
    exact congrArg _ (congrArg (fun ν : Measure ℝ => ‖charFun ν 1‖) (hstat a b).map_eq)
  let a := Real.log (f 1)
  have ha : a ≤ 0 := Real.log_nonpos (norm_nonneg _) (norm_charFun_le_one _)
  have hpos (u : ℝ) : ‖charFun μ |u|‖ = Real.exp (u ^ 2 * a) := by
    have he := exp_semigroup hf hzero hadd (⟨u ^ 2, sq_nonneg u⟩ : ℝ≥0)
    change ‖charFun μ (Real.sqrt (u ^ 2))‖ = Real.exp (u ^ 2 * a) at he
    rw [Real.sqrt_sq_eq_abs] at he; exact he
  have hG : IsGaussian μ := isGaussian_of_norm_charFun_eq_exp ha fun u => by
    rw [mul_comm a]
    rcases le_total 0 u with hu | hu
    · simpa [abs_of_nonneg hu] using hpos u
    · simpa [abs_of_nonpos hu] using hpos u
  exact ⟨(m 1).aemeasurable, hG⟩

private theorem scaled_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (m : ∀ t, Measurable (X t)) (h₀ : X 0 =ᵐ[P] fun _ => 0)
    (sc : ∀ r : ℝ≥0, 0 < r → IdentDistrib (fun ω t => X (r ^ 2 * t) ω) (fun ω t =>
        (r : ℝ) * X t ω) P P)
    (t : ℝ≥0) : IdentDistrib (X t) (fun ω => Real.sqrt t * X 1 ω) P P := by
  obtain rfl | ht := eq_or_ne t 0
  · simpa using IdentDistrib.of_ae_eq (m 0).aemeasurable h₀
  · have h := (sc (NNReal.sqrt t) (NNReal.sqrt_pos.mpr (pos_of_ne_zero ht))).comp
        (measurable_pi_apply (1 : ℝ≥0))
    simpa only [Function.comp_def, NNReal.sq_sqrt, mul_one, Real.coe_sqrt] using h

private theorem gaussian_marginals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (m : ∀ t, Measurable (X t)) (h₀ : X 0 =ᵐ[P] fun _ => 0)
        (hi : HasIndepIncrements X P)
    (hs : ∀ s t, IdentDistrib (fun ω => X (s + t) ω - X s ω) (X t) P P)
    (sc : ∀ t : ℝ≥0, IdentDistrib (X t) (fun ω => Real.sqrt t * X 1 ω) P P) :
    ∀ t, HasLaw (X t) (gaussianReal 0 ((Var[X 1; P]).toNNReal * t)) P := by
  have hg := marginal_one_gaussian m h₀ hi hs sc
  let μ := ∫ ω, X 1 ω ∂P
  let v := (Var[X 1; P]).toNNReal
  have law1 : HasLaw (X 1) (gaussianReal μ v) P := ⟨(m 1).aemeasurable, hg.map_eq_gaussianReal⟩
  have law (t : ℝ≥0) : HasLaw (X t) (gaussianReal ((Real.sqrt t) * μ) (t * v)) P := by
    have h := gaussianReal_const_mul law1 (Real.sqrt t)
    have he : NNReal.mk (Real.sqrt (t : ℝ) ^ 2) (sq_nonneg _) = t := NNReal.eq
        (Real.sq_sqrt t.coe_nonneg)
    refine ⟨(m t).aemeasurable, (sc t).map_eq.trans ?_⟩; simpa only [he] using h.map_eq
  have hmean (s t : ℝ≥0) : Real.sqrt (s + t) * μ - Real.sqrt s * μ = Real.sqrt t * μ := by
    have h := (hs s t).integral_eq
    rwa [integral_sub (law (s + t)).hasGaussianLaw.integrable (law s).hasGaussianLaw.integrable,
      (law (s + t)).integral_eq, (law s).integral_eq, (law t).integral_eq,
      integral_id_gaussianReal, integral_id_gaussianReal, integral_id_gaussianReal] at h
  have h2 := hmean 1 1
  norm_num at h2
  have hm : μ = 0 := by
    by_contra hm
    have he : Real.sqrt 2 * μ = 2 * μ := by linarith
    have he' := mul_right_cancel₀ hm he
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  intro t; simpa [hm, v, mul_comm] using law t

private theorem pre_law {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} {X : ℝ≥0 → A → ℝ} {Y : ℝ≥0 → B → ℝ}
    (mX : ∀ t, Measurable (X t)) (mY : ∀ t, Measurable (Y t)) (hX : IsPreBrownianReal X μ)
    (hY : IsPreBrownianReal Y ν) :
    IdentDistrib (fun a t => X t a) (fun b t => Y t b) μ ν := by
  have mx := (Measurable.of_eval mX).aemeasurable (μ := μ)
  have my := (Measurable.of_eval mY).aemeasurable (μ := ν)
  refine ⟨mx, my, ?_⟩
  have h₁ := isProjectiveLimit_map mx
  have h₂ := isProjectiveLimit_map my
  simp_rw [(hX.hasLaw _).map_eq] at h₁
  simp_rw [(hY.hasLaw _).map_eq] at h₂
  exact h₁.unique h₂

private theorem transfer_std {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : ℝ → A → ℝ} {Y : ℝ → B → ℝ}
    (hX : IsStandardBrownianMotion X μ) (mY : ∀ t, Measurable (Y t))
    (hc : ∀ᵐ b ∂ν, Continuous (fun t => Y t b))
    (h : IdentDistrib (fun a t => X t a) (fun b t => Y t b) μ ν) : IsStandardBrownianMotion Y ν
        where
  measurable := mY
  continuous_paths := hc
  start := h.ae_snd (p := fun x => x 0 = 0) (measurableSet_eq_fun (measurable_pi_apply _)
      measurable_const) hX.start
  gaussian := by
    constructor; intro I
    have he := h.comp (Finset.measurable_restrict I)
    refine ⟨he.aemeasurable_snd, ?_⟩
    exact he.map_eq ▸ (hX.gaussian.hasGaussianLaw I).isGaussian_map
  increment_law := fun s t hst => by
    have he := h.comp (u := fun b => b t - b s) ((measurable_pi_apply t).sub
        (measurable_pi_apply s))
    exact ⟨he.aemeasurable_snd, he.map_eq.symm.trans (hX.increment_law s t hst).map_eq⟩
  indep_increments := fun s t u v hs ht hu => by
    apply indepFun_of_identDistrib_pair (hX.indep_increments s t u v hs ht hu)
    exact h.comp (u := fun b => (b t - b s, b v - b u)) (by fun_prop)

private abbrev BM := brownianContinuousModification
private abbrev BMlaw := brownianProductLaw
private abbrev posB (ω : ℝ → ℝ) (t : ℝ≥0) := BM t ω
private abbrev negB (ω : ℝ → ℝ) (t : ℝ≥0) := BM (-(t : ℝ)) ω
private theorem bm_halves : IndepFun posB negB BMlaw := by
  have H := brownianContinuousModification_isStandardBrownianMotion
  have g := H.gaussian.comp_right (Sum.elim (fun t : ℝ≥0 => (t : ℝ)) (fun t : ℝ≥0 => -(t : ℝ)))
  have e : IsGaussianProcess (Sum.elim (fun (t : ℝ≥0) => BM t) (fun (t : ℝ≥0) => BM
      (-(t : ℝ)))) BMlaw := by
    convert g using 1; funext i; cases i <;> rfl
  apply e.indepFun_of_covariance_eq_zero (fun s => (H.measurable _).aemeasurable) (fun s =>
      (H.measurable _).aemeasurable)
  intro s t; rw [H.covariance_eq, abs_of_nonneg s.coe_nonneg, abs_neg, abs_of_nonneg t.coe_nonneg,
    abs_of_nonpos (by linarith [s.coe_nonneg, t.coe_nonneg] : -(t : ℝ) - (s : ℝ) ≤ 0)]; ring

private def joinPath (p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : ℝ) := p.1 t.toNNReal + p.2 (-t).toNNReal
private lemma join_meas : Measurable joinPath :=
  Measurable.of_eval fun _ => ((measurable_pi_apply _).comp measurable_fst).add
      ((measurable_pi_apply _).comp measurable_snd)
private lemma join_canon : (fun ω => joinPath (posB ω, negB ω)) =ᵐ[BMlaw] (fun ω t => BM t ω) := by
  filter_upwards [brownianContinuousModification_isStandardBrownianMotion.start] with ω h
  funext t; rcases le_total 0 t with h₁ | h₂
  · simp [joinPath, posB, negB, BM, Real.toNNReal_of_nonpos (neg_nonpos.mpr h₁), Real.coe_toNNReal
        _ h₁, h]
  · simp [joinPath, posB, negB, BM, Real.toNNReal_of_nonpos h₂, Real.coe_toNNReal _ (neg_nonneg.mpr
        h₂), h]

-- Replace the positive half of a two-sided Brownian path by an independent process with
-- the same one-sided law; keep the negative half from the auxiliary coordinate.
private lemma join_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℝ≥0 → Ω → ℝ} (mU : ∀ t, Measurable (U t)) (hu : IsBrownianReal U P) :
    IsStandardBrownianMotion (fun t (p : Ω × (ℝ → ℝ)) => joinPath ((U · p.1), negB p.2) t)
        (P.prod BMlaw) := by
  let X := fun ω t => U t ω
  have mx : Measurable X := Measurable.of_eval mU
  have mp : Measurable posB := Measurable.of_eval fun _ =>
      brownianContinuousModification_measurable _
  have mn : Measurable negB := Measurable.of_eval fun _ =>
      brownianContinuousModification_measurable _
  have hp := pre_law mU (fun t : ℝ≥0 => brownianContinuousModification_measurable
      (t : ℝ)) hu.toIsPreBrownianReal
    brownianContinuousModification_isBrownianReal.toIsPreBrownianReal
  have hind : IndepFun (fun p : Ω × (ℝ → ℝ) => X p.1) (fun p => negB p.2) (P.prod BMlaw) :=
      indepFun_prod mx mn
  have he : IdentDistrib (fun p : Ω × (ℝ → ℝ) => (X p.1, negB p.2)) (fun ω => (posB ω, negB ω))
      (P.prod BMlaw) BMlaw := by
    refine ⟨((mx.comp measurable_fst).prodMk (mn.comp measurable_snd)).aemeasurable,
        (mp.prodMk mn).aemeasurable, ?_⟩
    apply (hind.map_prod_eq_prod_map_map (mx.comp measurable_fst).aemeasurable
        (mn.comp measurable_snd).aemeasurable).trans
    rw [bm_halves.map_prod_eq_prod_map_map mp.aemeasurable mn.aemeasurable]
    rw [← Measure.map_map mx measurable_fst, ← Measure.map_map mn measurable_snd,
      measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]; exact congrArg (fun ν : Measure
          (ℝ≥0 → ℝ) => ν.prod (BMlaw.map negB)) hp.map_eq
  have H := brownianContinuousModification_isStandardBrownianMotion
  have e := he.comp join_meas
  apply transfer_std H _ _ ((e.trans (IdentDistrib.of_ae_eq e.aemeasurable_snd join_canon)).symm)
  · intro t; exact ((mU _).comp measurable_fst).add ((H.measurable _).comp measurable_snd)
  · filter_upwards [(measurePreserving_fst (μ := P) (ν := BMlaw)).quasiMeasurePreserving.ae hu.cont,
      (measurePreserving_snd (μ := P) (ν := BMlaw)).quasiMeasurePreserving.ae H.continuous_paths]
          with p h₁ h₂
    exact (h₁.comp continuous_real_toNNReal).add (h₂.comp (continuous_neg.comp
        (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_neg))))

private lemma couple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (m : ∀ t, Measurable (X t)) (hi : HasIndepIncrements X P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (v : ℝ≥0) (hl : ∀ t, HasLaw (X t) (gaussianReal 0 (v * t)) P) :
    ∃ B : ℝ → Ω × (ℝ → ℝ) → ℝ, IsStandardBrownianMotion B (P.prod BMlaw) ∧
      ∀ᵐ p ∂(P.prod BMlaw), ∀ t : ℝ≥0, X t p.1 = Real.sqrt v * B t p := by
  have H := brownianContinuousModification_isStandardBrownianMotion
  by_cases hv : v = 0
  · subst v
    refine ⟨fun t p => BM t p.2, ?_, ?_⟩
    · apply transfer_std H (fun t => (H.measurable t).comp measurable_snd)
          (measurePreserving_snd.quasiMeasurePreserving.ae H.continuous_paths)
      let f := fun ω t => BM t ω
      have mf : Measurable f := Measurable.of_eval H.measurable
      refine ⟨mf.aemeasurable, (mf.comp measurable_snd).aemeasurable, ?_⟩
      change BMlaw.map f = (P.prod BMlaw).map (f ∘ Prod.snd)
      rw [← Measure.map_map mf measurable_snd, measurePreserving_snd.map_eq]
    · have h0 (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω = 0 := by
        apply HasLaw.ae_eq_of_dirac; simpa using hl t
      have hz := ae_all_iff.mpr fun n => h0 (TopologicalSpace.denseSeq ℝ≥0 n)
      have hf : ∀ᵐ ω ∂P, ∀ t, X t ω = 0 := by
        filter_upwards [hc, hz] with ω hω hq
        exact fun t => congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hω
            (continuous_const (y := (0 : ℝ))) (funext hq)) t
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hf] with p hp
      intro t; simpa using hp t
  · let c := Real.sqrt (v : ℝ)
    have hc0 : c ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_of_ne_zero hv))).ne'
    let U := fun t ω => (c⁻¹ : ℝ) * X t ω
    have mU (t) : Measurable (U t) := measurable_const.mul (m t)
    have hu : IsBrownianReal U P := by
      refine ⟨(hi.smul (c⁻¹ : ℝ)).isPreBrownianReal_of_hasLaw (fun t => ?_), ?_⟩
      · have h := gaussianReal_const_mul (hl t) c⁻¹
        have ev : NNReal.mk (c⁻¹ ^ 2) (sq_nonneg _) * (v * t) = t := by
          apply NNReal.coe_injective; simp only [NNReal.coe_mul, NNReal.coe_mk, inv_pow]
          rw [show c ^ 2 = (v : ℝ) from Real.sq_sqrt v.coe_nonneg]; field_simp [hv]
        simpa only [mul_zero, ev] using h
      · filter_upwards [hc] with ω hω; exact continuous_const.mul hω
    refine ⟨fun t p => joinPath ((U · p.1), negB p.2) t, join_brownian mU hu, ?_⟩
    filter_upwards [(measurePreserving_snd (μ := P) (ν := BMlaw)).quasiMeasurePreserving.ae
        H.start] with p hp
    intro t; change X t p.1 = c * (c⁻¹ * X (t : ℝ).toNNReal p.1 + BM (-((-(t : ℝ)).toNNReal : ℝ))
        p.2)
    simp only [Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.mpr t.coe_nonneg),
        NNReal.coe_zero,
      neg_zero, hp, add_zero]; field_simp

private lemma congr_driver {W V : ℝ → ℝ} {D g} (h : SatisfiesMaximalLoewnerEquation W D g)
    (hV : Continuous V) (he : ∀ t : ℝ, 0 ≤ t → W t = V t) : SatisfiesMaximalLoewnerEquation V D
        g := by
  have tr {f k : ℝ → ℝ} (H : ∀ t : ℝ, 0 ≤ t → f t = k t) {z t} :
      HasLoewnerForwardExtension f z t → HasLoewnerForwardExtension k z t := by
    rintro ⟨hz, T, hT, γ, h0, hd, hu⟩; refine ⟨hz, T, hT, γ, h0,?_, hu⟩
    intro s hs; simpa only [loewnerField, H s hs.1] using hd s hs
  refine ⟨h.domain_zero, fun _ hz => h.maps_zero hz, ?_, ?_, hV, ?_, fun _ ht => h.bijOn ht,
    fun _ ht _ hz => h.conformalAt ht hz⟩
  · intro z hz; simpa only [loewnerField, he 0 le_rfl] using h.hasDerivWithinAt_zero hz
  · intro t ht z hz; simpa only [IsLoewnerSolutionAt, loewnerField, he t ht.le] using
        h.isLoewnerSolutionAt ht hz
  · intro t ht; rw [h.domain_eq ht]; ext z; exact ⟨tr he, tr (fun t ht => (he t ht).symm)⟩

private theorem reflect_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (h : IsStandardBrownianMotion B P) (k : ℝ) :
    IdentDistrib (fun ω (t : ℝ≥0) => sleDriving k B ω t) (fun ω (t : ℝ≥0) => -sleDriving k B ω t) P
        P := by
  have H := pre_law (fun t : ℝ≥0 => h.measurable (t : ℝ)) (fun t : ℝ≥0 => (h.measurable
      (t : ℝ)).neg)
    h.isBrownianReal.toIsPreBrownianReal h.isBrownianReal.toIsPreBrownianReal.neg
  let f := fun (b : ℝ≥0 → ℝ) (t : ℝ≥0) => Real.sqrt k * b t
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)
  simpa only [f, Function.comp_def, Pi.neg_apply, mul_neg, sleDriving_apply] using H.comp hf

end

@[expose] public section

/-- **Schramm's characterization of chordal SLE.** An increasing compact upper-half-plane
hull process, generated by a continuous driver starting at zero with half-plane capacity `2t`,
whose entire law is scale invariant and satisfies the domain Markov property, has a unique
parameter `κ ≥ 0`. Its driver has continuous paths and jointly independent stationary
increments; on a law-preserving extension of the sample space it equals `√κ B_t + αt` almost
surely with `α = 0`, and its Loewner chain is chordal SLE `κ`. Reflection symmetry follows
and is not assumed.

Hull laws and hull history use the product sigma-algebra of distance coordinates: `hScale`
and `hDomainMarkov` compare laws of `schrammHullCoordinates`, with `hHullMeasurable` (the
random-closed-set coordinate measurability condition implicit in the probabilistic statement)
and `hDriverMeasurable` as the measurability assumptions; `IdentDistrib` also requires
almost-everywhere measurability of both processes. Real-indexed drivers and Loewner maps
extend the nonnegative-time processes; all hull laws, histories, and driver conclusions
concern nonnegative times. `hCapacity` is imposed on the supplied total maps `g ω t`: both
`HasHalfPlaneCapacity` limits range over `cocompact ℂ`, so the chosen total extension
satisfies the hydrodynamic normalization on the whole plane, not only on the surviving
domain. The Brownian witness lives on an extension `Q` whose first marginal has law `P`,
allowing `κ = 0` even when the original space supports no nondegenerate Brownian motion; the
identity `W = √κ B + αt` holds `Q`-almost surely for all nonnegative times, and the driver on
the original space is equal in law to the SLE driver there. Both `IsBrownianReal` on
nonnegative times and the repository's real-indexed `IsChordalSLE` are asserted for that
witness.

Schramm's cited propositions concern the radial loop-erased random walk limit under conformal
invariance. They do not prove the chordal statement on a probability extension. The extension and
the normalization of the supplied total maps on the whole plane are conventions of the statement
here.

Sources: O. Schramm, *Scaling limits of loop-erased random walks and uniform spanning trees*,
Israel J. Math. 118 (2000), §4, Propositions 4.1–4.2 (arXiv:math/9904022v2), DOI:
10.1007/BF02803524; G. F. Lawler, *Conformally Invariant
Processes in the Plane* (2005), Chapter 6, §6.1, DOI: 10.1090/surv/114; W. Werner, *Random planar
curves and Schramm–Loewner evolutions* (2004), §1.3, DOI: 10.1007/978-3-540-39982-7_2. -/
theorem schramm_characterization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℝ≥0 → Set ℂ) (W : Ω → ℝ → ℝ)
    (D : Ω → ℝ → Set ℂ) (g : Ω → ℝ → ℂ → ℂ)
    (hHull : ∀ᵐ ω ∂P, ∀ t, IsCompactHull (K ω t))
    (hIncreasing : ∀ᵐ ω ∂P, Monotone (K ω))
    (hDomains : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      D ω t = UpperHalfPlane.upperHalfPlaneSet \ K ω t)
    (hLoewner : ∀ᵐ ω ∂P, SatisfiesMaximalLoewnerEquation (W ω) (D ω) (g ω))
    (hStart : ∀ᵐ ω ∂P, W ω 0 = 0)
    (hCapacity : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasHalfPlaneCapacity (g ω t) (2 * t))
    (hHullMeasurable : ∀ (t : ℝ≥0) (z : ℂ),
      Measurable fun ω => Metric.infEDist z (K ω t))
    (hDriverMeasurable : ∀ t : ℝ≥0, Measurable fun ω => W ω t)
    (hScale : ∀ r : ℝ≥0, 0 < r →
      IdentDistrib
        (fun ω => schrammHullCoordinates
          (fun t => (fun z : ℂ => ((r : ℝ) : ℂ) * z) '' K ω t))
        (fun ω => schrammHullCoordinates (fun t => K ω (r ^ 2 * t))) P P)
    (hDomainMarkov : ∀ s : ℝ≥0,
      IdentDistrib
        (fun ω => schrammHullCoordinates (schrammMappedFutureHull (K ω) (W ω) (g ω) s))
        (fun ω => schrammHullCoordinates (K ω)) P P ∧
      IndepFun
        (fun ω => schrammHullCoordinates (schrammMappedFutureHull (K ω) (W ω) (g ω) s))
        (fun ω => schrammHullCoordinates (fun u : Set.Iic s => K ω u)) P) :
    (∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => W ω t) ∧
    HasIndepIncrements (fun (t : ℝ≥0) ω => W ω t) P ∧
    (∀ s : ℝ≥0,
      IdentDistrib (fun ω (t : ℝ≥0) => W ω (s + t) - W ω s)
        (fun ω (t : ℝ≥0) => W ω t) P P) ∧
    (∀ r : ℝ≥0, 0 < r →
      IdentDistrib (fun ω (t : ℝ≥0) => W ω (r ^ 2 * t))
        (fun ω (t : ℝ≥0) => (r : ℝ) * W ω t) P P) ∧
    IdentDistrib (fun ω (t : ℝ≥0) => W ω t)
      (fun ω (t : ℝ≥0) => -W ω t) P P ∧
    ∃! κ : ℝ, 0 ≤ κ ∧
      ∃ α : ℝ, α = 0 ∧
      ∃ Q : Measure (Ω × (ℝ → ℝ)), ∃ B : ℝ → (Ω × (ℝ → ℝ)) → ℝ,
        IsProbabilityMeasure Q ∧
        HasLaw (fun p : Ω × (ℝ → ℝ) => p.1) P Q ∧
        IsBrownianReal (fun (t : ℝ≥0) p => B t p) Q ∧
        IsChordalSLE κ B Q (fun p => D p.1) (fun p => g p.1) ∧
        (∀ᵐ p ∂Q, ∀ t : ℝ≥0, W p.1 t = sleDriving κ B p t + α * t) ∧
        IdentDistrib (fun ω (t : ℝ≥0) => W ω t)
          (fun p (t : ℝ≥0) => sleDriving κ B p t) P Q := by
  let X := fun (t : ℝ≥0) (ω : Ω) => W ω t
  have good : ∀ᵐ ω ∂P, SatisfiesMaximalLoewnerEquation (W ω) (D ω) (g ω) ∧
      K ω = kh (W ω) ∧ W ω 0 = 0 := by
    filter_upwards [hLoewner, hHull, hIncreasing, hDomains, hStart] with ω h hK hI hD h₀
    exact ⟨h, funext (eq_canonical_hull h hK hI hD), h₀⟩
  have cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => W ω t) :=
    hLoewner.mono fun _ h => h.continuous_driving.comp NNReal.continuous_coe
  have hm (s : ℝ≥0) := driver_markov good s (hCapacity.mono fun _ h => h s)
    (hDomainMarkov s).1 (hDomainMarkov s).2
  have hi : HasIndepIncrements X P := independent_increments (fun s => (hm s).2)
  have sc := driver_scale (good.mono fun ω h => ⟨h.1.continuous_driving, h.2⟩)
  have scale (r : ℝ≥0) (hr : 0 < r) := sc r hr (hScale r hr)
  let v := (Var[X 1; P]).toNNReal
  have law : ∀ t, HasLaw (X t) (gaussianReal 0 (v * t)) P := gaussian_marginals hDriverMeasurable
      hStart hi
    (fun s t => (hm s).1.comp (measurable_pi_apply t)) (scaled_eval hDriverMeasurable hStart scale)
  let Q := P.prod BMlaw
  obtain ⟨B, hB, he⟩ := couple hDriverMeasurable hi cont v law
  have proj : MeasurePreserving (Prod.fst : Ω × (ℝ → ℝ) → Ω) Q P := measurePreserving_fst
  have mCoords : Measurable (fun ω => schrammHullCoordinates (K ω)) :=
    Measurable.of_eval fun t => Measurable.of_eval (hHullMeasurable t)
  have mX : AEMeasurable (fun ω (t : ℝ≥0) => X t ω) P := by
    apply (read_path_meas.comp mCoords).aemeasurable.congr
    filter_upwards [good] with ω H; change readAll (schrammHullCoordinates (K ω)) = _
    rw [H.2.1]; exact read_path H.1.continuous_driving H.2.2
  have hfirst : IdentDistrib (fun ω (t : ℝ≥0) => X t ω) (fun (p : Ω × (ℝ → ℝ)) (t : ℝ≥0) =>
      X t p.1) P Q := by
    refine ⟨mX, mX.comp_quasiMeasurePreserving proj.quasiMeasurePreserving, ?_⟩
    change _ = Q.map ((fun ω (t : ℝ≥0) => X t ω) ∘ Prod.fst)
    have mx := (Measurable.of_eval hDriverMeasurable)
    rw [← Measure.map_map (show Measurable (fun ω (t : ℝ≥0) => X t ω) from mx) proj.measurable,
        proj.map_eq]
  have hEq : (fun p (t : ℝ≥0) => X t p.1) =ᵐ[Q] (fun p (t : ℝ≥0) => sleDriving v B p t) :=
    he.mono fun _ h => funext h
  have hsle := hfirst.trans (IdentDistrib.of_ae_eq hfirst.aemeasurable_snd hEq)
  refine ⟨cont, hi, fun s => (hm s).1, scale, ?_, ⟨v, ?_, ?_⟩⟩
  · let negPath := fun (w : ℝ≥0 → ℝ) t => -w t
    have hneg : Measurable negPath := Measurable.of_eval fun _ => (measurable_pi_apply _).neg
    exact hsle.trans ((reflect_std hB v).trans (hsle.comp hneg).symm)
  · refine ⟨v.coe_nonneg, 0, rfl, Q, B, inferInstance, proj.hasLaw, hB.isBrownianReal,
      ⟨v.coe_nonneg, hB, ?_⟩, ?_, hsle⟩
    · filter_upwards [proj.quasiMeasurePreserving.ae hLoewner, he, hB.continuous_paths] with p h eq
          hb
      exact congr_driver h (continuous_const.mul hb) (fun t ht => eq ⟨t, ht⟩)
    · filter_upwards [he] with p e
      intro t; rw [zero_mul, add_zero]; exact e t
  · rintro κ ⟨hκ, _, _, Q', B', hQ', _, _, hSLE, _, hid⟩
    have eval := (hid.comp (measurable_pi_apply (1 : ℝ≥0))).variance_eq
    change Var[X 1; P] = Var[fun p => Real.sqrt κ * B' 1 p; Q'] at eval
    rw [variance_const_mul, Real.sq_sqrt hκ, hSLE.isBrownian.variance_eq_abs, abs_one,
        mul_one] at eval
    exact eval.symm.trans (Real.coe_toNNReal _ (variance_nonneg _ _)).symm

end

end StatMech.SLE
