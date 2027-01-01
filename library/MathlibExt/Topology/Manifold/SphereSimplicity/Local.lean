/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Manifold.SphereSimplicity.NearLift
public import MathlibExt.Topology.Manifold.SphereSimplicity.Wrapping
public import MathlibExt.Topology.Manifold.SphereSimplicity.Normal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Extension in one chart and local factorization

For homeomorphisms sufficiently near the identity, compress the lift inside
a single chart and extend it by the identity. This extension and its quotient
with the given map each fix a neighborhood, possibly at different points.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set Metric OnePoint Filter _root_.Topology

variable {V X : Type*} [NormedAddCommGroup V] [ProperSpace V]
  [TopologicalSpace X] [T2Space X]

private lemma extend_map (e : OpenPartialHomeomorph V X) {R : ℝ}
    (hr : closedBall 0 R ⊆ e.source) (f : V ≃ₜ V) (hf : ∀ x, R ≤ ‖x‖ → f x = x) :
    ∃ F : X → X, Continuous F ∧ (∀ x ∈ e.source, F (e x) = e (f x)) ∧
      ∀ y ∉ e.target, F y = y := by
  classical
  let F (y : X) := if y ∈ e.target then e (f (e.symm y)) else y
  have inside (x : V) (hx : x ∈ e.source) : F (e x) = e (f x) := by
    unfold F
    rw [ite_eq_left (e.map_source hx), e.left_inv hx]
  have outside (y : X) (hy : y ∉ e '' closedBall 0 R) : F y = y := by
    by_cases h : y ∈ e.target
    · have h' : R ≤ ‖e.symm y‖ := le_of_not_gt (fun h' =>
        hy ⟨e.symm y, by rw [mem_closedBall, dist_zero_right]; exact h'.le, e.right_inv h⟩)
      unfold F
      rw [ite_eq_left h, hf _ h', e.right_inv h]
    exact ite_eq_right h
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, inside, fun y hy => ite_eq_right hy⟩
  intro y
  by_cases h : y ∈ e '' closedBall 0 R
  · obtain ⟨x, hx, rfl⟩ := h
    have h₁ := e.map_source (hr hx)
    have h₂ : f (e.symm (e x)) ∈ e.source := by
      rw [e.left_inv (hr hx)]
      rcases lt_or_ge ‖x‖ R with hl | hl
      · exact hr (by rw [mem_closedBall, dist_zero_right]; exact (support_image f hf hl).le)
      rw [hf _ hl]; exact hr hx
    have hc : ContinuousAt (f ∘ e.symm) (e x) :=
      f.continuous.continuousAt.comp (e.continuousAt_symm h₁)
    have hc' : ContinuousAt (e ∘ f ∘ e.symm) (e x) :=
      (e.continuousAt h₂).comp (f := f ∘ e.symm) hc
    apply hc'.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds h₁] with z hz
    exact ite_eq_left hz
  have hc := ((isCompact_closedBall (0 : V) R).image_of_continuousOn
    (e.continuousOn.mono hr)).isClosed
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [hc.isOpen_compl.mem_nhds h] with z hz
  exact outside z hz

private lemma extend_chart (e : OpenPartialHomeomorph V X) {R : ℝ}
    (hr : closedBall 0 R ⊆ e.source) (f : V ≃ₜ V) (hf : ∀ x, R ≤ ‖x‖ → f x = x) :
    ∃ F : X ≃ₜ X, ∀ x ∈ e.source, F (e x) = e (f x) := by
  have hi x h : f.symm x = x := f.symm_apply_eq.mpr (hf x h).symm
  obtain ⟨F, cF, hF, hF'⟩ := extend_map e hr f hf
  obtain ⟨G, cG, hG, hG'⟩ := extend_map e hr f.symm hi
  have maps (g : V ≃ₜ V) (h : ∀ x, R ≤ ‖x‖ → g x = x) (x : V) (hx : x ∈ e.source) :
      g x ∈ e.source := by
    rcases lt_or_ge ‖x‖ R with hl | hl
    · exact hr (by rw [mem_closedBall, dist_zero_right]; exact (support_image g h hl).le)
    rwa [h x hl]
  have inv (y : X) : G (F y) = y ∧ F (G y) = y := by
    by_cases h : y ∈ e.target
    · obtain ⟨x, hx, rfl⟩ := e.surjOn h
      rw [hF x hx, hG x hx, hG _ (maps f hf x hx), hF _ (maps f.symm hi x hx),
        f.symm_apply_apply, f.apply_symm_apply]
      trivial
    rw [hF' y h, hG' y h]
    simp [hF' y h]
  exact ⟨⟨⟨F, G, fun y => (inv y).1, fun y => (inv y).2⟩, cF, cG⟩, hF⟩

variable [TopologicalSpace (X ≃ₜ X)] [LocallyCompactSpace X]
  (ht : IsInducing (observes X))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

include ht in
private lemma local_factor {q : E × ℝ → X} (hq : IsLocalHomeomorph q)
    {K : Set (E × ℝ)} (hk : IsCompact K)
    (move : ∀ x : E × ℝ, |x.2| ≤ 12 →
      ∃ e : (E × ℝ) ≃ᵢ (E × ℝ), e x ∈ K ∧ ∀ y, q (e y) = q y) :
    ∀ᶠ h : X ≃ₜ X in 𝓝 1, ∃ (g : X ≃ₜ X) (z : X), (∀ᶠ x in 𝓝 z, g x = x) ∧
      ∀ᶠ x in 𝓝 (q 0), g x = h x := by
  let e := (hq.localInverseAt 0).symm
  have h₀ : (0 : E × ℝ) ∈ e.source := hq.self_mem_localInverseAt_target
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds h₀)
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  have hball : closedBall 0 (2 * r) ⊆ e.source :=
    (closedBall_subset_ball (by unfold r; linarith)).trans hsub
  obtain ⟨hc, hi⟩ := joint_eval ht
  filter_upwards [lift_collar hq hk move 1 id rfl hc hi (half_pos hr)] with h ⟨F, hd, hf⟩
  obtain ⟨G, hg, hs⟩ := compression hr F hd
  obtain ⟨g, he⟩ := extend_chart e hball G hs
  have he' (x) (hx : x ∈ e.source) : g (q x) = q (G x) := by
    simpa only [e, hq.localInverseAt_symm] using he x hx
  let w : E × ℝ := (0, 3 * r)
  have hw : ‖w‖ = 3 * r := by
    simp [w, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hr, hr.le]
  have hmem : w ∈ e.source := hsub (by
    rw [mem_ball, dist_zero_right, hw]; unfold r; linarith)
  refine ⟨g, q w, ?_, ?_⟩
  · rw [← hq.map_nhds_eq w, eventually_map]
    filter_upwards [e.open_source.mem_nhds hmem, continuous_norm.continuousAt.eventually
      (lt_mem_nhds (show 2 * r < ‖w‖ by linarith))] with x hx hx'
    exact (he' x hx).trans (congrArg q (hs x (le_of_lt hx')))
  rw [← hq.map_nhds_eq 0, eventually_map]
  filter_upwards [e.open_source.mem_nhds h₀, ball_mem_nhds (0 : E × ℝ) (half_pos hr),
    (continuous_snd.abs.continuousAt (x := (0 : E × ℝ))).eventually
      (gt_mem_nhds (show |(0 : E × ℝ).2| < 1 / 10 by simp))] with x hx hx' ht'
  rw [mem_ball] at hx'
  obtain ⟨ha, hb⟩ := hf x (le_of_lt ht')
  have hfx : ‖F x‖ ≤ r := by
    rw [← dist_zero_right]
    linarith [dist_triangle (F x) x 0]
  have hxx : ‖x‖ ≤ r := by rw [← dist_zero_right]; linarith
  have heq := hg x
  rw [compress_eq hr hxx, compress_eq hr hfx] at heq
  rw [he' x hx, heq]
  exact hb


/-- Suppose every point of a locally compact Hausdorff space is the pole of a
one-point compactification chart of `(Fin n → ℝ) × ℝ`, and its homeomorphism
group has the topology induced by both compact-open maps. A subgroup invariant
under conjugation by the identity component and containing a nonidentity
element contains the entire identity component. -/
theorem component_le_of_charts (ht : IsInducing (observes X)) (n : ℕ)
    (charts : ∀ p : X, ∃ c : OnePoint ((Fin n → ℝ) × ℝ) ≃ₜ X, c ∞ = p)
    (N : Subgroup (X ≃ₜ X)) (hn : ∀ h ∈ connectedComponent 1, ∀ k ∈ N, h * k * h⁻¹ ∈ N)
    (k : X ≃ₜ X) (hk : k ∈ N) (hne : k ≠ 1) : connectedComponent 1 ⊆ (N : Set (X ≃ₜ X)) := by
  have exists_x : ∃ x : X, k x ≠ x := by
    by_contra! h
    exact hne (Homeomorph.ext h)
  obtain ⟨x, _⟩ := exists_x
  obtain ⟨c, _⟩ := charts x
  have mem (g : X ≃ₜ X) (p : X) (hg : ∀ᶠ y in 𝓝 p, g y = y) : g ∈ N := by
    obtain ⟨b, rfl⟩ := charts p
    exact fixed_near_mem ht N hn b k hk hne g hg
  obtain ⟨q, K, hq, hK, move⟩ := wrapping n
  have hc := c.isLocalHomeomorph.comp isOpenEmbedding_coe.isLocalHomeomorph
  have hm : ∀ x : (Fin n → ℝ) × ℝ, |x.2| ≤ 12 →
      ∃ e : ((Fin n → ℝ) × ℝ) ≃ᵢ ((Fin n → ℝ) × ℝ), e x ∈ K ∧
        ∀ y, (c ∘ OnePoint.some ∘ q) (e y) = (c ∘ OnePoint.some ∘ q) y := by
    intro y hy
    obtain ⟨e, he, h⟩ := move y hy
    exact ⟨e, he, fun z => congrArg (c ∘ OnePoint.some) (h z)⟩
  apply component_subset ht N
  filter_upwards [local_factor ht (hc.comp hq) hK hm] with h ⟨g, z, hg, he⟩
  have h₁ := mem g z hg
  have h₂ : g⁻¹ * h ∈ N := by
    apply mem _ (c (q 0))
    filter_upwards [he] with y hy
    rw [Homeomorph.mul_apply, Homeomorph.inv_apply, ← hy, g.symm_apply_apply]
  simpa using N.mul_mem h₁ h₂

end MathlibExt.Topology.Manifold.SphereSimplicity
