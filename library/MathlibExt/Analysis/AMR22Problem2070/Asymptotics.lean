/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.Coordinates
import MathlibExt.Analysis.AMR22Problem2070.Grid
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Piecewise

/-!
# Growth of the primitive

The two Wirtinger errors control real directional derivatives on either side. The change of
variables in the lower half has Jacobian `φ'`, bounded above and away from zero. This gives a
single integrable bound on the squared speeds in the physical plane, as the grid estimate requires.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.ConformalWelding

open _root_.Complex MeasureTheory Filter Set Topology
open scoped ContDiff

private lemma change_real (φ : ℝ ≃o ℝ) (hd : Differentiable ℝ φ) {k : ℂ → ℝ}
    (hk : Integrable k volume) :
    Integrable (fun p : ℝ × ℝ => |deriv φ p.1| * k (point φ p)) volume := by
  let f := Prod.map φ (id : ℝ → ℝ)
  have hf : Function.Bijective f := φ.bijective.prodMap Function.bijective_id
  let L (p : ℝ × ℝ) := ((deriv φ p.1) • (1 : ℝ →L[ℝ] ℝ)).prodMap (1 : ℝ →L[ℝ] ℝ)
  have h (p : ℝ × ℝ) : HasFDerivAt f (L p) p := by
    have h₁ : HasFDerivAt φ (deriv φ p.1 • (1 : ℝ →L[ℝ] ℝ)) p.1 := by
      convert (hd p.1).hasDerivAt.hasFDerivAt using 1
      ext
      simp [mul_comm]
    exact h₁.prodMap p (hasFDerivAt_id _)
  have hdet (p : ℝ × ℝ) : (L p).det = deriv φ p.1 := by
    change LinearMap.det (LinearMap.prodMap (deriv φ p.1 • (1 : ℝ →ₗ[ℝ] ℝ))
      (1 : ℝ →ₗ[ℝ] ℝ)) = _
    rw [LinearMap.det_prodMap, LinearMap.det_smul]
    simp
  have hi : Integrable (k ∘ point id) volume :=
    (volume_preserving_equiv_real_prod.symm measurableEquivRealProd)
      |>.integrable_comp_of_integrable hk
  have hi' := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) MeasurableSet.univ
    (fun p _ => (h p).hasFDerivWithinAt) hf.1.injOn (k ∘ point id)
  simp only [image_univ, hf.2.range_eq, integrableOn_univ, hdet, smul_eq_mul] at hi'
  exact hi'.mp hi

private lemma bounds (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private def energy (u v : ℂ → ℂ) (z : ℂ) :=
  2 * (‖deriv u z - partialD (-I) v z‖ ^ 2 + ‖partialD I v z‖ ^ 2)

private lemma partial_bounds {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ u z)
    (hv : DifferentiableAt ℝ v z) :
    ‖fderiv ℝ (u - v) z 1‖ ^ 2 ≤ energy u v z ∧
    ‖fderiv ℝ (u - v) z I‖ ^ 2 ≤ energy u v z := by
  rw [fderiv_sub (hu.restrictScalars ℝ) hv, hu.hasDerivAt.complexToReal_fderiv.fderiv]
  simp only [sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  constructor
  · have h : deriv u z - fderiv ℝ v z 1 =
        (deriv u z - partialD (-I) v z) - partialD I v z := by unfold partialD; ring
    rw [h]
    exact bounds _ _
  · have h : deriv u z * I - fderiv ℝ v z I =
        I * ((deriv u z - partialD (-I) v z) - -partialD I v z) := by
      unfold partialD
      linear_combination -(fderiv ℝ v z I) * I_sq
    rw [h, norm_mul, norm_I, one_mul]
    simpa only [norm_neg, energy] using bounds (deriv u z - partialD (-I) v z) (-partialD I v z)

private def areaError (W m : Pair) (z : ℂ) :=
  if 0 < z.im then energy W.1 m.1 z else if z.im < 0 then energy W.2 m.2 z else 0

private lemma area_nonneg (W m : Pair) (z : ℂ) : 0 ≤ areaError W m z := by
  unfold areaError energy
  split_ifs <;> positivity

private lemma area_integrable {W m : Pair} {q : ℂ → ℂ}
    (he : MemLp (D I m) 2 volume) (hq : MemLp (q - D (-I) m) 2 volume)
    (hu : deriv W.1 =ᵐ[volume.restrict {z : ℂ | 0 < z.im}] q)
    (hl : deriv W.2 =ᵐ[volume.restrict {z : ℂ | z.im < 0}] q) :
    Integrable (areaError W m) volume := by
  have h₁ := (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he
  have h₂ := (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have ht := ((h₂.add h₁).const_mul (2 : ℝ)).indicator
    (show MeasurableSet {z : ℂ | z.im ≠ 0} from
      (isClosed_eq continuous_im continuous_const).isOpen_compl.measurableSet)
  apply ht.congr
  filter_upwards [(ae_restrict_iff' (isOpen_lt continuous_const continuous_im).measurableSet).mp hu,
    (ae_restrict_iff' (isOpen_lt continuous_im continuous_const).measurableSet).mp hl] with z h h'
  rcases lt_trichotomy 0 z.im with hz | hz | hz
  · simp [areaError, indicator, hz.ne', hz, energy, h hz, D, join]
  · simp [areaError, indicator, hz.symm]
  · simp [areaError, indicator, hz.ne, hz, not_lt.mpr hz.le, energy, h' hz, D, join]

private lemma line_bounds {u v : ℂ → ℂ} {x y : ℝ} {a : ℝ → ℝ} (ha : DifferentiableAt ℝ a x)
    (hu : DifferentiableAt ℂ u (point a (x, y))) (hv : DifferentiableAt ℝ v (point a (x, y))) :
    HasDerivAt (fun t => (u - v) (point a (t, y)))
      (deriv a x • fderiv ℝ (u - v) (point a (x, y)) 1) x ∧
    HasDerivAt (fun t => (u - v) (point a (x, t)))
      (fderiv ℝ (u - v) (point a (x, y)) I) y := by
  have h := ((hu.restrictScalars ℝ).sub hv).hasFDerivAt
  have h₁ : HasDerivAt (fun t => point a (t, y)) (↑(deriv a x) : ℂ) x := by
    simpa only [point, mk_eq_add_mul_I] using ha.hasDerivAt.ofReal_comp.add_const ((y : ℂ) * I)
  have h₂ : HasDerivAt (fun t => point a (x, t)) I y := by
    simpa only [point, mk_eq_add_mul_I, id_eq, ofReal_one, one_mul] using
      (((hasDerivAt_id' y).ofReal_comp).mul_const I).const_add (a x : ℂ)
  refine ⟨?_, h.comp_hasDerivAt y h₂⟩
  rw [← map_smul, real_smul, mul_one]
  exact h.comp_hasDerivAt x h₁

private lemma matched_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) {m : Pair}
    (hm : Matched φ m) : Continuous (physical φ m) := by
  have hc := (hm.2.1.continuous.comp (point_continuous hφ)).if_le
    (hm.1.continuous.comp (point_continuous continuous_id)) continuous_snd
    (continuous_const (y := (0 : ℝ))) (by
      intro p hp
      simp only [Function.comp_apply, point, hp, id_eq]
      exact (hm.2.2 p.1).symm)
  have h : physical φ m = fun p =>
      if p.2 ≤ 0 then (m.2 ∘ point φ) p else (m.1 ∘ point id) p := by
    funext p
    by_cases hp : 0 < p.2
    · simp [physical, hp, not_le.mpr hp]
    · simp [physical, hp, le_of_not_gt hp]
  rwa [h]

private lemma speeds {φ : ℝ → ℝ} {W m : Pair} {u v : ℂ → ℂ} {a : ℝ → ℝ} {x y E : ℝ}
    (h : ∀ᶠ p in 𝓝 (x, y), (physical φ W - physical φ m) p = (u - v) (point a p))
    (ha : DifferentiableAt ℝ a x) (hu : DifferentiableAt ℂ u (point a (x, y)))
    (hv : DifferentiableAt ℝ v (point a (x, y)))
    (h₁ : |deriv a x| ^ 2 * energy u v (point a (x, y)) ≤ E)
    (h₂ : energy u v (point a (x, y)) ≤ E) :
    DifferentiableAt ℝ (fun t => (physical φ W - physical φ m) (t, y)) x ∧
    ‖deriv (fun t => (physical φ W - physical φ m) (t, y)) x‖ ^ 2 ≤ E ∧
    DifferentiableAt ℝ (fun t => (physical φ W - physical φ m) (x, t)) y ∧
    ‖deriv (fun t => (physical φ W - physical φ m) (x, t)) y‖ ^ 2 ≤ E := by
  obtain ⟨hx, hy⟩ := line_bounds ha hu hv
  have hx' := hx.congr_of_eventuallyEq ((continuous_id.prodMk
    (continuous_const (y := y))).tendsto x |>.eventually h)
  have hy' := hy.congr_of_eventuallyEq (((continuous_const (y := x)).prodMk
    continuous_id).tendsto y |>.eventually h)
  simp only [id_eq] at hx' hy'
  obtain ⟨hu', hv'⟩ := partial_bounds hu hv
  refine ⟨hx'.differentiableAt, ?_, hy'.differentiableAt, ?_⟩
  · rw [hx'.deriv, norm_smul, Real.norm_eq_abs, mul_pow]
    exact (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)).trans h₁
  · rw [hy'.deriv]
    exact hv'.trans h₂

/-- Let the identification be a differentiable order isomorphism with derivative between two
positive constants and a chart at each real point. If a matched `C¹` pair has square-integrable
`∂̄` and uniformly bounded oscillation on physical squares of side two, there is a holomorphic
pair differing from it by at most `K * sqrt (‖p‖ + 3)` at each physical point `p`, for some
`K ≥ 0`. -/
theorem corrected_model (φ : ℝ ≃o ℝ) (hd : Differentiable ℝ φ)
    (hc : ∀ x : ℝ, ∃ e : OpenPartialHomeomorph ℂ ℂ, Chart φ e ∧ (x : ℂ) ∈ e.source)
    {c C : ℝ} (hc₀ : 0 < c) (hc₁ : ∀ x, c ≤ deriv φ x) (hc₂ : ∀ x, deriv φ x ≤ C)
    {m : Pair} (hm : Matched φ m) (he : MemLp (D I m) 2 volume)
    {B : ℝ} (hB : 0 ≤ B) (hosc : ∀ p q : ℝ × ℝ, |p.1 - q.1| ≤ 2 → |p.2 - q.2| ≤ 2 →
      ‖physical φ m p - physical φ m q‖ ≤ B) :
    ∃ W : Pair, HolomorphicPair φ W ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ × ℝ,
      ‖physical φ W p - physical φ m p‖ ≤ K * Real.sqrt (‖p‖ + 3) := by
  obtain ⟨q, hw, hq⟩ := weakCorrection hd φ.monotone φ.surjective hm he
  have hD : LocallyIntegrable (D (-I) m) volume := by
    have h₁ (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) : Continuous (partialD (-I) f) := by
      have hv := hf.continuous_fderiv one_ne_zero
      exact continuous_const.mul ((hv.clm_apply continuous_const).add
        (continuous_const.mul (hv.clm_apply continuous_const)))
    rw [locallyIntegrable_iff]
    intro K hk
    have hu : MeasurableSet {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
      |>.measurableSet
    exact Integrable.piecewise hu.nullMeasurableSet
      ((h₁ _ hm.1).continuousOn.integrableOn_compact hk).integrableOn
      ((h₁ _ hm.2.1).continuousOn.integrableOn_compact hk).integrableOn
  have hqi : LocallyIntegrable q volume := by
    simpa only [sub_add_cancel] using (hq.locallyIntegrable (by norm_num)).add hD
  obtain ⟨W, hW, hu, hl⟩ := exists_primitive φ.continuous hc hqi hw
  let k := areaError W m
  have hk : Integrable k volume := area_integrable he hq hu hl
  have htop : Integrable (k ∘ point id) volume :=
    (volume_preserving_equiv_real_prod.symm measurableEquivRealProd)
      |>.integrable_comp_of_integrable hk
  let A := C + 1 / c
  have hC := hc₀.trans_le ((hc₁ 0).trans (hc₂ 0))
  have hA : 0 < A := by unfold A; positivity
  let J (p : ℝ × ℝ) := k (point id p) + A * (|deriv φ p.1| * k (point φ p))
  have hJ : Integrable J volume := htop.add ((change_real φ hd hk).const_mul A)
  have hn (p : ℝ × ℝ) : 0 ≤ J p := add_nonneg (area_nonneg _ _ _)
    (mul_nonneg hA.le (mul_nonneg (abs_nonneg _) (area_nonneg _ _ _)))
  have hp := parameter_exists φ hc
  refine ⟨W, hW, grid_bound (hW.continuous hp) (matched_continuous φ.continuous hm)
    (fun z p => hW.max (hp p).some z) hB hosc hJ hn ?_⟩
  intro x y hy
  rcases lt_or_gt_of_ne hy with hy | hy
  · have dh := hc₀.trans_le (hc₁ x)
    have he' : k (point φ (x, y)) = energy W.2 m.2 (point φ (x, y)) := by
      simp [k, areaError, point, hy, not_lt.mpr hy.le]
    have hb : A * |deriv φ x| * energy W.2 m.2 (point φ (x, y)) ≤ J (x, y) := by
      rw [← he', mul_assoc]
      exact le_add_of_nonneg_left (area_nonneg _ _ _)
    have h₀ : 0 ≤ energy W.2 m.2 (point φ (x, y)) := he' ▸ area_nonneg W m _
    refine speeds (a := φ) (u := W.2) (v := m.2) ?_ (hd x)
      (hW.below.differentiableAt ((isOpen_lt continuous_im continuous_const).mem_nhds hy))
      (hm.2.1.differentiable one_ne_zero _) ?_ ?_
    · filter_upwards [(continuous_snd.tendsto (x, y)).eventually (eventually_lt_nhds hy)]
        with p h
      simp [physical, not_lt.mpr (le_of_lt h)]
    · refine (mul_le_mul_of_nonneg_right ?_ h₀).trans hb
      rw [sq, abs_of_pos dh]
      exact mul_le_mul_of_nonneg_right
        ((hc₂ x).trans (le_add_of_nonneg_right (by positivity))) dh.le
    · apply le_trans _ hb
      apply le_mul_of_one_le_left h₀
      rw [abs_of_pos dh]
      have hdiv : 1 ≤ 1 / c * deriv φ x := by
        rw [one_div, inv_mul_eq_div]
        exact (one_le_div hc₀).mpr (hc₁ x)
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) dh.le)
  · have hb : energy W.1 m.1 (point id (x, y)) ≤ J (x, y) := by
      have he' : k (point id (x, y)) = energy W.1 m.1 (point id (x, y)) := by
        simp [k, areaError, point, hy]
      rw [← he']
      exact le_add_of_nonneg_right
        (mul_nonneg hA.le (mul_nonneg (abs_nonneg _) (area_nonneg _ _ _)))
    refine speeds (a := id) (u := W.1) (v := m.1) ?_ (differentiableAt_id)
      (hW.above.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hy))
      (hm.1.differentiable one_ne_zero _) ?_ hb
    · filter_upwards [(continuous_snd.tendsto (x, y)).eventually (eventually_gt_nhds hy)]
        with p h
      simp [physical, h]
    · simpa using hb

end MathlibExt.Analysis.ConformalWelding
