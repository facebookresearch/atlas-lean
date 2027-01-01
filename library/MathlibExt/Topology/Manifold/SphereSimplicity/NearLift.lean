/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Manifold.SphereSimplicity.Periodization
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-!
# Small lifts on an unbounded slab

For a local homeomorphism from a metric space, a compact set meeting each
orbit in the slab under isometries preserving the map supplies a uniform
injectivity radius. The tube lemma gives nearby lifts over this compact set. Uniqueness
makes the transported lifts continuous.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set Metric Filter _root_.Topology

variable {X S M : Type*} [MetricSpace X] [TopologicalSpace S] [TopologicalSpace M]
  {p : X → S} {K U : Set X}

private lemma inj_radius (hp : IsLocalHomeomorph p) (hk : IsCompact K)
    (move : ∀ x ∈ U, ∃ e : X ≃ᵢ X, e x ∈ K ∧ ∀ y, p (e y) = p y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ U, InjOn p (ball x r) := by
  have cover : K ⊆ ⋃ x, (hp.localInverseAt x).target :=
    fun x _ => mem_iUnion.mpr ⟨x, hp.self_mem_localInverseAt_target⟩
  obtain ⟨r, hr, h⟩ := lebesgue_number_lemma_of_metric hk
    (fun x => (hp.localInverseAt x).open_target) cover
  refine ⟨r, hr, ?_⟩
  intro x hx y hy z hz he
  obtain ⟨e, hk', ep⟩ := move x hx
  obtain ⟨a, ha⟩ := h _ hk'
  apply e.injective
  exact hp.injOn_localInverseAt_target (x := a)
    (ha (by rwa [mem_ball, e.dist_eq])) (ha (by rwa [mem_ball, e.dist_eq]))
    (by rw [ep, ep, he])

private lemma nearby (hp : IsOpenMap p) (hc : Continuous p) (hk : IsCompact K)
    {r : ℝ} (hr : 0 < r) (a : M) (f : M → S → S) (fa : ∀ s, f a s = s)
    (hf : Continuous (fun q : M × S => f q.1 q.2)) :
    ∀ᶠ m in 𝓝 a, ∀ x ∈ K, ∃ z, dist z x < r ∧ p z = f m (p x) := by
  let V := Prod.map (id : X → X) p '' {q : X × X | dist q.2 q.1 < r}
  have ho : IsOpen V := (IsOpenMap.id.prodMap hp) _
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)
  let H (q : M × X) := (q.2, f q.1 (p q.2))
  have hh : Continuous H := continuous_snd.prodMk
    (hf.comp (continuous_fst.prodMk (hc.comp continuous_snd)))
  have hsub : ({a} : Set M) ×ˢ K ⊆ H ⁻¹' V := by
    rintro ⟨b, x⟩ ⟨hb, _⟩
    change b = a at hb
    subst b
    exact ⟨(x, x), by simpa using hr, Prod.ext rfl (fa _).symm⟩
  obtain ⟨u, v, hu, _, ha, hv, h⟩ := generalized_tube_lemma isCompact_singleton hk
    (ho.preimage hh) hsub
  filter_upwards [hu.mem_nhds (ha rfl)] with m hm x hx
  obtain ⟨⟨y, z⟩, hz, he⟩ := h (show (m, x) ∈ u ×ˢ v from ⟨hm, hv hx⟩)
  have e : y = x := congrArg Prod.fst he
  subst y
  exact ⟨z, hz, congrArg Prod.snd he⟩

private lemma continuous_lift (hp : IsLocalHomeomorph p) {r : ℝ}
    (hi : ∀ x ∈ U, InjOn p (ball x r)) {g : X → S} (hg : Continuous g) (F : X → X)
    (hl : ∀ x ∈ U, dist (F x) x < r ∧ p (F x) = g x) : ContinuousOn F U := by
  intro x hx
  let e := hp.localInverseAt (F x)
  have hs : g x ∈ e.source := (hl x hx).2 ▸ hp.apply_self_mem_localInverseAt_source
  have he : F x = e (g x) := by rw [← (hl x hx).2]; exact hp.localInverseAt_apply_self.symm
  have hc : ContinuousAt (e ∘ g) x :=
    (e.continuousAt hs).comp hg.continuousAt
  have hd : dist ((e ∘ g) x) x < r := by rw [Function.comp_apply, ← he]; exact (hl x hx).1
  apply hc.continuousWithinAt.congr_of_eventuallyEq _ he
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hg.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)),
    mem_nhdsWithin_of_mem_nhds ((hc.dist continuousAt_id).eventually (gt_mem_nhds hd))]
    with y hy hy' hd'
  exact hi y hy (hl y hy).1 hd' ((hl y hy).2.trans
    (hp.apply_localInverseAt_of_mem (x := F x) hy').symm)


private lemma lift_near (hp : IsLocalHomeomorph p) (hk : IsCompact K)
    (move : ∀ x ∈ U, ∃ e : X ≃ᵢ X, e x ∈ K ∧ ∀ y, p (e y) = p y)
    {r : ℝ} (hr : 0 < r) (hi : ∀ x ∈ U, InjOn p (ball x r))
    (a : M) (f : M → S → S) (fa : ∀ s, f a s = s)
    (hf : Continuous (fun q : M × S => f q.1 q.2)) :
    ∀ᶠ m in 𝓝 a, ∃ F : X → X, ContinuousOn F U ∧
      ∀ x ∈ U, dist (F x) x < r ∧ p (F x) = f m (p x) := by
  filter_upwards [nearby hp.isOpenMap hp.continuous hk hr a f fa hf] with m h
  have ex : ∀ x, ∃ y, x ∈ U → dist y x < r ∧ p y = f m (p x) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨e, he, ep⟩ := move x hx
      obtain ⟨z, hd, hz⟩ := h _ he
      exact ⟨e.symm z, fun _ => ⟨by rwa [← e.dist_eq, e.apply_symm_apply],
        by rw [← ep (e.symm z), e.apply_symm_apply, hz, ep]⟩⟩
    exact ⟨x, fun h' => (hx h').elim⟩
  choose F hF using ex
  have hc : Continuous (fun x => f m (p x)) := hf.comp (continuous_const.prodMk hp.continuous)
  exact ⟨F, continuous_lift hp hi hc F hF, hF⟩

variable {E : Type*} [MetricSpace E]

private lemma lift_inverse {q : E × ℝ → S} {r : ℝ} (hr : r ≤ 1 / 10)
    (hi : ∀ x : E × ℝ, |x.2| ≤ 12 → InjOn q (ball x (2 * r)))
    (h : S ≃ₜ S) {F G : E × ℝ → E × ℝ}
    (hf : ∀ x, |x.2| ≤ 12 → dist (F x) x < r ∧ q (F x) = h (q x))
    (hg : ∀ x, |x.2| ≤ 12 → dist (G x) x < r ∧ q (G x) = h.symm (q x))
    (x : E × ℝ) (hx : |x.2| ≤ 10) : G (F x) = x := by
  obtain ⟨hd, he⟩ := hf x (by grind)
  have hy : |(F x).2| ≤ 12 := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    grind
  obtain ⟨hd', he'⟩ := hg _ hy
  apply hi x (by grind)
  · rw [mem_ball]
    linarith [dist_triangle (G (F x)) (F x) x]
  · exact mem_ball_self (by linarith [show 0 ≤ dist (F x) x from dist_nonneg])
  rw [he', he, h.symm_apply_apply]

/-- On the product of a metric space with the line, suppose a compact set meets
the orbit of every point of absolute height at most twelve under isometries
preserving a local homeomorphism `q`. For a family of
homeomorphisms equal to the identity at `a` with jointly continuous evaluation in
both directions, sufficiently near `a` there is a global homeomorphism of displacement
at most thirteen that lifts the family exactly on `|x.2| ≤ 1/10`
with displacement below positive `ε`. -/
theorem lift_collar {q : E × ℝ → S} (hq : IsLocalHomeomorph q)
    {L : Set (E × ℝ)} (hk : IsCompact L)
    (move : ∀ x : E × ℝ, |x.2| ≤ 12 →
      ∃ e : (E × ℝ) ≃ᵢ (E × ℝ), e x ∈ L ∧ ∀ y, q (e y) = q y)
    (a : M) (f : M → S ≃ₜ S) (fa : f a = 1)
    (hf : Continuous (fun z : M × S => f z.1 z.2))
    (hg : Continuous (fun z : M × S => (f z.1).symm z.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in 𝓝 a, ∃ e : (E × ℝ) ≃ₜ (E × ℝ), (∀ x, dist (e x) x ≤ 13) ∧
      ∀ x, |x.2| ≤ 1 / 10 → dist (e x) x < ε ∧ q (e x) = f m (q x) := by
  let A : Set (E × ℝ) := {x | |x.2| ≤ 12}
  obtain ⟨d, hd, hinj⟩ := inj_radius (U := A) hq hk move
  let r := min (d / 2) (min ε (1 / 10))
  have hr : 0 < r := lt_min (half_pos hd) (lt_min hε (by norm_num))
  have hr' : r ≤ 1 / 10 := by unfold r; grind
  have hi : ∀ x ∈ A, InjOn q (ball x r) :=
    fun x hx => (hinj x hx).mono (ball_subset_ball (by unfold r; grind))
  have hi' : ∀ x ∈ A, InjOn q (ball x (2 * r)) :=
    fun x hx => (hinj x hx).mono (ball_subset_ball (by unfold r; grind))
  filter_upwards [lift_near hq hk move hr hi a (fun m => f m) (by simp [fa]) hf,
    lift_near hq hk move hr hi a (fun m => (f m).symm) (by intro s; rw [fa]; rfl) hg]
    with m ⟨F, cf, hF⟩ ⟨G, cg, hG⟩
  have sub : {x : E × ℝ | |x.2| ≤ 10} ⊆ A := fun _ h => le_trans h (by grind : (10 : ℝ) ≤ 12)
  let b : Slab E :=
    ⟨F, G, cf.mono sub, cg.mono sub,
      fun x h => (hF x (sub h)).1.le.trans hr', fun x h => (hG x (sub h)).1.le.trans hr',
      lift_inverse hr' hi' (f m) hF hG, lift_inverse hr' hi' (f m).symm hG hF⟩
  obtain ⟨e, h, he⟩ := b.periodize
  refine ⟨e, h, fun x hx => ?_⟩
  rw [he x hx]
  have h' := hF x (show |x.2| ≤ 12 by grind)
  exact ⟨h'.1.trans_le (by unfold r; grind), h'.2⟩

end MathlibExt.Topology.Manifold.SphereSimplicity
