/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Manifold.SphereSimplicity.Component
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Homeomorphisms supported away from a point

Restrict to the complement of the chosen point. Positive dilations extend over
infinity in the identity component, as do homeomorphisms fixing the exterior
of a ball, by shrinking their supports.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set Filter OnePoint _root_.Topology

variable {E X : Type*} [NormedAddCommGroup E] [TopologicalSpace X]

private lemma restrict_plane (c : OnePoint E ≃ₜ X) (g : X ≃ₜ X) (hg : g (c ∞) = c ∞) :
    ∃ f : E → E, Continuous f ∧ ∀ x, c (f x) = g (c x) := by
  have ex (x : E) : ∃ y : E, c y = g (c x) := by
    have h : c.symm (g (c x)) ≠ ∞ := by
      intro e
      have he := c.symm_apply_eq.mp e
      exact coe_ne_infty x (c.injective (g.injective (he.trans hg.symm)))
    obtain ⟨y, hy⟩ := ne_infty_iff_exists.mp h
    exact ⟨y, by rw [hy, c.apply_symm_apply]⟩
  choose f hf using ex
  refine ⟨f, ?_, hf⟩
  apply (c.isEmbedding.comp isOpenEmbedding_coe.isEmbedding).isInducing.continuous_iff.mpr
  exact (g.continuous.comp (c.continuous.comp continuous_coe)).congr
    (fun x => (hf x).symm)

theorem plane_of_fixed_near (c : OnePoint E ≃ₜ X) (g : X ≃ₜ X)
    (hg : ∀ᶠ x in 𝓝 (c ∞), g x = x) :
    ∃ (f : E ≃ₜ E) (r : ℝ), 0 < r ∧ (∀ x, r ≤ ‖x‖ → f x = x) ∧ plane c f = g := by
  have h := hg.self_of_nhds
  obtain ⟨f, cf, hf⟩ := restrict_plane c g h
  obtain ⟨j, cj, hj⟩ := restrict_plane c g.symm (g.symm_apply_eq.mpr h.symm)
  let e : E ≃ₜ E := {
    toFun := f
    invFun := j
    left_inv := fun x => coe_injective (c.injective (by rw [hj, hf, g.symm_apply_apply]))
    right_inv := fun x => coe_injective (c.injective (by rw [hf, hj, g.apply_symm_apply]))
    continuous_toFun := cf
    continuous_invFun := cj }
  obtain ⟨K, ⟨_, hk⟩, hK⟩ := hasBasis_nhds_infty.eventually_iff.mp
    (c.continuous.continuousAt.eventually hg)
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  refine ⟨e, max R 0 + 1, by grind, ?_, ?_⟩
  · intro x hx
    have hx' : x ∉ K := fun hmem => by
      have he := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at he
      grind
    have ha : g (c x) = c x := hK (Or.inl ⟨x, hx', rfl⟩)
    exact coe_injective (c.injective ((hf x).trans ha))
  · apply Homeomorph.ext
    intro x
    obtain ⟨y, rfl⟩ := c.surjective x
    revert y
    rw [OnePoint.forall]
    exact ⟨(plane_infty c e).trans h.symm, fun x => (plane_coe c e x).trans (hf x)⟩

/-- A homeomorphism of a normed additive commutative group fixing all points of norm
at least `r` maps the open ball about zero of radius `r` into itself,
by `Set.SurjOn.mapsTo_compl`. -/
theorem support_image (f : E ≃ₜ E) {r : ℝ} (h : ∀ x, r ≤ ‖x‖ → f x = x)
    {x : E} (hx : ‖x‖ < r) : ‖f x‖ < r := by
  have hs : Set.SurjOn f {y | r ≤ ‖y‖} {y | r ≤ ‖y‖} := fun y hy => ⟨y, hy, h y hy⟩
  exact lt_of_not_ge (hs.mapsTo_compl f.injective (x := x) (not_le.mpr hx))

theorem dist_of_support (f : E ≃ₜ E) {r : ℝ} (hr : 0 < r)
    (h : ∀ x, r ≤ ‖x‖ → f x = x) (x : E) : dist (f x) x ≤ 2 * r := by
  rcases lt_or_ge ‖x‖ r with hx | hx
  · rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [support_image f h hx])
  rw [h x hx, dist_self]
  positivity

variable [NormedSpace ℝ E]

private def shrink (f : E ≃ₜ E) (t : ℝ) : E ≃ₜ E :=
  if h : t = 0 then 1 else
    let s : E ≃ₜ E := Homeomorph.smulOfNeZero t h
    (s.symm.trans f).trans s

private lemma shrink_apply (f : E ≃ₜ E) {t : ℝ} (ht : t ≠ 0) (x : E) :
    shrink f t x = t • f (t⁻¹ • x) := by
  unfold shrink
  rw [dite_eq_right ht]
  rfl

private lemma shrink_continuous (f : E ≃ₜ E) {D : ℝ} (hd : ∀ x, dist (f x) x ≤ D) :
    Continuous (fun z : ℝ × E => shrink f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases ht : t = 0
  · subst t
    let b (z : ℝ × E) := |z.1| * D + dist z.2 x
    have hb : Continuous b := by unfold b; fun_prop
    have hz : b (0, x) = 0 := by simp [b]
    have h₀ (y : E) : shrink f 0 y = y := by simp [shrink]
    change Tendsto _ _ (𝓝 (shrink f 0 x))
    rw [h₀, tendsto_iff_dist_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto b (𝓝 (0, x)) (𝓝 0) from by
        simpa only [hz] using hb.tendsto (0, x)) (fun _ => dist_nonneg)
    rintro ⟨s, y⟩
    apply (dist_triangle (shrink f s y) y x).trans
    apply add_le_add_left
    change dist (shrink f s y) y ≤ |s| * D
    by_cases hs : s = 0
    · simp [hs, h₀]
    rw [shrink_apply _ hs, dist_eq_norm,
      show s • f (s⁻¹ • y) - y = s • (f (s⁻¹ • y) - s⁻¹ • y) by
        rw [smul_sub, smul_inv_smul₀ hs], norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)
  have hc : ContinuousAt (fun z : ℝ × E => z.1 • f (z.1⁻¹ • z.2)) (t, x) :=
    continuousAt_fst.smul (f.continuous.continuousAt.comp
      ((continuousAt_fst.inv₀ ht).smul continuousAt_snd))
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds ht)] with z hz
  exact shrink_apply f hz _


variable [TopologicalSpace (X ≃ₜ X)] (ht : IsInducing (observes X)) (c : OnePoint E ≃ₜ X)

include ht in
theorem bounded_mem_component (f : E ≃ₜ E) {D : ℝ} (hd : ∀ x, dist (f x) x ≤ D) :
    plane c f ∈ connectedComponent 1 := by
  have hi (x : E) : dist (f.symm x) x ≤ D := by simpa [dist_comm] using hd (f.symm x)
  have he (t : ℝ) : (shrink f t).symm = shrink f.symm t := by
    unfold shrink
    split <;> rfl
  have h₀ : shrink f 0 = 1 := by simp [shrink]
  have h₁ : shrink f 1 = f := by
    ext x
    rw [shrink_apply _ one_ne_zero]
    simp
  rw [← h₁]
  exact plane_mem_component ht c (shrink f) 0 1 h₀ (shrink_continuous f hd)
    (by simp_rw [he]; exact shrink_continuous f.symm hi)

include ht in
theorem dilation_mem_component (s : ℝ) (hs : 0 < s) :
    plane c (Homeomorph.smulOfNeZero s hs.ne') ∈ connectedComponent 1 := by
  let f (t : Ioi (0 : ℝ)) : E ≃ₜ E := Homeomorph.smulOfNeZero t.val t.property.ne'
  have : PreconnectedSpace (Ioi (0 : ℝ)) := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_Ioi
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  apply plane_mem_component ht c f ⟨1, zero_lt_one⟩ ⟨s, hs⟩
  · ext x
    change (1 : ℝ) • x = x
    rw [one_smul]
  · exact (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  · exact ((continuous_subtype_val.comp continuous_fst).inv₀
      (fun z => z.1.property.ne')).smul continuous_snd

end MathlibExt.Topology.Manifold.SphereSimplicity
