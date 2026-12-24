/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compact families of continuous lifts

A continuous map between metric spaces has totally disconnected fibers on a compact set
exactly when small oscillation of its values on a connected subset forces that subset itself
to be small, uniformly over the subsets. This transfers equicontinuity from compositions to
continuous lifts on a locally connected domain if the lifts share a compact range bound.
If $p$ is proper and all its fibers are totally disconnected, postcomposition by $p$ on maps
from a compact, locally connected space is proper. No local inverse or unique choice of lift
is required.
-/

public section

open Metric Filter Set Function Topology
open scoped Topology BoundedContinuousFunction

namespace MathlibExt.CompactLifts

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

private lemma separate_fiber {F : Set Y} (hk : IsCompact F) (hd : IsTotallyDisconnected F)
    {a b : Y} (ha : a ∈ F) (hb : b ∈ F) (hne : a ≠ b) :
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ a ∈ U ∧ b ∈ V ∧ F ⊆ U ∪ V := by
  let _ := isCompact_iff_compactSpace.mp hk
  let _ := totallyDisconnectedSpace_subtype_iff.mpr hd
  let x : F := ⟨a, ha⟩
  let y : F := ⟨b, hb⟩
  have nxy : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨s, hs, hx, hy⟩ := exists_isClopen_of_totally_separated nxy
  let j : F → Y := Subtype.val
  have hj : Continuous j := continuous_subtype_val
  have dis : Disjoint (j '' s) (j '' sᶜ) := disjoint_image_image fun u hu v hv eq ↦
    hv (Subtype.val_injective eq ▸ hu)
  obtain ⟨U, V, ho, ho', us, vs, huv⟩ := normal_separation (hs.1.isCompact.image hj).isClosed
    (hs.compl.1.isCompact.image hj).isClosed dis
  refine ⟨U, V, ho, ho', huv, us ⟨x, hx, rfl⟩, vs ⟨y, hy, rfl⟩, ?_⟩
  intro c hc; by_cases mem : (⟨c, hc⟩ : F) ∈ s
  · exact Or.inl (us ⟨⟨c, hc⟩, mem, rfl⟩)
  · exact Or.inr (vs ⟨⟨c, hc⟩, mem, rfl⟩)

/-- **A uniform oscillation test for totally disconnected fibers on a compact set.**
Let $p:Y\to Z$ be continuous between metric spaces and let $K\subseteq Y$ be compact. The fibers
of $p$ inside $K$ are totally disconnected exactly when for each $\varepsilon>0$ there is a
$\delta>0$ with the following property: if all pairs in a connected subset of $K$ have images
less than $\delta$ apart, the pairs themselves are less than $\varepsilon$ apart. The subset
being tested need not be closed.

Source: proved here. -/
theorem small_connected_iff (p : C(Y, Z)) {K : Set Y} (hK : IsCompact K) :
    (∀ z, IsTotallyDisconnected (K ∩ p ⁻¹' {z})) ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ S ⊆ K, IsPreconnected S → (∀ a ∈ S, ∀ b ∈ S, dist (p a) (p b) < δ) →
        ∀ a ∈ S, ∀ b ∈ S, dist a b < ε := by
  constructor
  · intro light ε he; by_contra! fail
    let r (n : ℕ) := 1/((n : ℝ)+1)
    choose S sub con near a ha b hb far using fun n : ℕ ↦ fail (r n) (by dsimp [r]; positivity)
    obtain ⟨q, hq, φ, mono, lim⟩ := (hK.prod hK).tendsto_subseq
      (x := fun n ↦ (a n, b n)) fun n ↦ ⟨sub n (ha n), sub n (hb n)⟩
    have la : Tendsto (a ∘ φ) atTop (𝓝 q.1) := continuous_fst.continuousAt.tendsto.comp lim
    have lb : Tendsto (b ∘ φ) atTop (𝓝 q.2) := continuous_snd.continuousAt.tendsto.comp lim
    have lr : Tendsto (r ∘ φ) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp
      mono.tendsto_atTop
    have pa := (p.continuous.tendsto q.1).comp la
    have pb := (p.continuous.tendsto q.2).comp lb
    have pe : p q.1 = p q.2 := dist_le_zero.mp <| le_of_tendsto_of_tendsto' (pa.dist pb) lr
      (fun n ↦ (near (φ n) _ (ha _) _ (hb _)).le)
    have ne := he.trans_le (ge_of_tendsto' (la.dist lb) fun n ↦ far (φ n))
    let F := K ∩ p ⁻¹' {p q.1}
    obtain ⟨U, V, uo, vo, dis, qu, qv, cover⟩ := separate_fiber
      (hK.inter_right (isClosed_singleton.preimage p.continuous)) (light (p q.1))
      (show q.1 ∈ F from ⟨hq.1, rfl⟩) (show q.2 ∈ F from ⟨hq.2, pe.symm⟩) (dist_pos.mp ne)
    let bad := p '' (K \ (U ∪ V))
    have outside : p q.1 ∉ bad := by
      rintro ⟨u, ⟨hk, hnot⟩, eq⟩; exact hnot (cover ⟨hk, eq⟩)
    have closed : IsClosed bad := ((hK.diff (uo.union vo)).image p.continuous).isClosed
    obtain ⟨η, hη, avoid⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds outside)
    have closeA := pa.eventually (ball_mem_nhds _ (half_pos hη))
    obtain ⟨n, au, bv, dn, rn⟩ := ((la.eventually (uo.mem_nhds qu)).and
      ((lb.eventually (vo.mem_nhds qv)).and (closeA.and
        (lr.eventually (eventually_lt_nhds (half_pos hη)))))).exists
    have inside : S (φ n) ⊆ U ∪ V := by
      intro c hc; by_contra no
      have hdist := near (φ n) c hc _ (ha _)
      have d : dist (p c) (p q.1) < η := by
        change dist (p (a (φ n))) (p q.1) < η/2 at dn; change r (φ n) < η/2 at rn
        linarith [dist_triangle (p c) (p (a (φ n))) (p q.1)]
      exact avoid (mem_ball.mpr d) ⟨c, ⟨sub _ hc, no⟩, rfl⟩
    have side := (con (φ n)).subset_left_of_subset_union uo vo dis inside ⟨_, ha _, au⟩
    exact Set.disjoint_left.mp dis (side (hb _)) bv
  · intro small z S sub con a ha b hb; by_contra ne
    obtain ⟨δ, hd, h⟩ := small (dist a b) (dist_pos.mpr ne)
    have same : ∀ u ∈ S, p u = z := fun u hu ↦ (sub hu).2
    exact (lt_irrefl _) (h S (sub.trans inter_subset_left) con
      (fun u hu v hv ↦ by simp [same u hu, same v hv, hd]) a ha b hb)

/-- **Equicontinuity of continuous lifts follows from equicontinuity after projection.**
Suppose $p:Y\to Z$ is continuous between metric spaces and a family of continuous maps
from a locally connected space to $Y$ takes values in a common compact set $K$. If the fibers
inside $K$ are totally disconnected and the compositions with $p$ are equicontinuous, the
original maps are equicontinuous. The domain need not be compact.

Source: proved here. -/
theorem equicontinuous_lifts {X ι : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (p : C(Y, Z)) {K : Set Y} (hK : IsCompact K)
    (light : ∀ z, IsTotallyDisconnected (K ∩ p ⁻¹' {z}))
    (F : ι → C(X, Y)) (bound : ∀ i x, F i x ∈ K) (eqc : Equicontinuous fun i x ↦ p (F i x)) :
    Equicontinuous fun i x ↦ F i x := by
  intro x; apply Metric.equicontinuousAt_iff_pair.mpr; intro ε he
  obtain ⟨δ, hd, small⟩ := (small_connected_iff p hK).mp light ε he
  obtain ⟨U, hu, osc⟩ := Metric.equicontinuousAt_iff_pair.mp (eqc x) δ hd
  obtain ⟨V, ⟨vo, xv, cv⟩, vu⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hu
  refine ⟨V, vo.mem_nhds xv, fun u hU v hV i ↦ ?_⟩
  apply small (F i '' V) (by rintro _ ⟨t, _, rfl⟩; exact bound i t)
    (cv.isPreconnected.image _ (F i).continuous.continuousOn) ?_ _ ⟨u, hU, rfl⟩ _ ⟨v, hV, rfl⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact osc s (vu hs) t (vu ht) i

/-- **Postcomposition by a proper map with totally disconnected fibers is proper.**
Let $X$ be compact and locally connected, and let $p:Y\to Z$ be a proper continuous map
between metric spaces whose fibers are totally disconnected. In the uniform topology on
continuous maps from $X$, the preimage of every compact family under $f\mapsto p\circ f$ is
compact. In particular this gives compactness of all continuous lifts together, not just of a
chosen branch.

Source: proved here. -/
theorem proper_postcomp (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] (p : C(Y, Z)) (hp : IsProperMap p)
    (light : ∀ z, IsTotallyDisconnected (p ⁻¹' {z})) :
    IsProperMap (fun f : C(X, Y) ↦ p.comp f) := by
  apply isProperMap_iff_isCompact_preimage.mpr; refine ⟨p.continuous_postcomp, ?_⟩
  intro L hL
  let _ := isCompact_iff_compactSpace.mp hL
  let ev (fx : L × X) := fx.1.val fx.2
  have evc : Continuous ev := (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  let K := p ⁻¹' range ev
  have hk : IsCompact K := hp.isCompact_preimage (isCompact_range evc)
  have eqc : Equicontinuous fun (f : L) (x : X) ↦ f.val x := by
    intro x; apply Metric.equicontinuousAt_iff_right.mpr; intro ε he
    let A : Set (X × L) := {u | ε ≤ dist (u.2.val x) (u.2.val u.1)}
    have cl : IsClosed A := isClosed_le continuous_const (((continuous_subtype_val.comp
      continuous_snd).eval continuous_const).dist ((continuous_subtype_val.comp continuous_snd).eval
        continuous_fst))
    have outside : x ∉ Prod.fst '' A := by
      rintro ⟨⟨y, f⟩, bad, rfl⟩; exact he.not_ge (by simpa [A] using bad)
    have nh := (isClosedMap_fst_of_compactSpace A cl).isOpen_compl.mem_nhds outside
    filter_upwards [nh] with y hy f
    exact lt_of_not_ge (fun h ↦ hy ⟨(y, f), h, rfl⟩)
  let e := (ContinuousMap.isometryEquivBoundedOfCompact X Y).toHomeomorph
  let A := (fun f : C(X, Y) ↦ p.comp f) ⁻¹' L
  have clA : IsClosed A := hL.isClosed.preimage p.continuous_postcomp
  change IsCompact A; apply e.symm.isCompact_preimage.mp
  let B := e.symm ⁻¹' A
  let F (f : B) : C(X, Y) := e.symm f.val
  have fy (f : B) : p.comp (F f) ∈ L := f.2
  have bound (f : B) (x : X) : F f x ∈ K := ⟨(⟨_, fy f⟩, x), rfl⟩
  apply BoundedContinuousFunction.arzela_ascoli₂ K hk B (clA.preimage e.symm.continuous)
    (fun f x hf ↦ bound ⟨f, hf⟩ x)
  exact equicontinuous_lifts p hk (fun z s hs ↦ light z s (hs.trans inter_subset_right)) F bound
    (eqc.comp fun f ↦ ⟨p.comp (F f), fy f⟩)

end MathlibExt.CompactLifts
