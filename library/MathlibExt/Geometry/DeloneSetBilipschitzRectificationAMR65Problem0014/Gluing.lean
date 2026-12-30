/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Radial
import MathlibExt.Geometry.Manifold.InvarianceOfDomain
import MathlibExt.Topology.Geometric.JordanCurve
import Mathlib.Tactic

/-!
# Pasting disk charts across a chord

An unbounded connected exterior that avoids both child boundaries avoids both disks. Its
frontier therefore misses both open disks. This rules out one disk lying inside the other.
-/

open Set Function Metric Filter Topology
open scoped NNReal _root_.Manifold

namespace MathlibExt.Geometry.PlanarFilling

variable {s t u v : Set ℂ} {f g : ℂ → ℂ}

private theorem open_image (hs : IsOpen s) (hc : ContinuousOn f s) (hi : InjOn f s) :
    IsOpen (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  have : Nonempty s := h.to_subtype
  let : ChartedSpace ℂ s := hs.isOpenEmbedding_subtypeVal.singletonChartedSpace
  rw [← range_domRestrict]
  exact (Manifold.InvarianceOfDomainWanted.invarianceOfDomain_chartedSpace
    𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) rfl rfl (s.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hc)
      (injOn_iff_injective.mp hi)).isOpen_range

private theorem Chart.image_interior (hs : IsCompact s) (h : Chart s f) :
    f '' interior s = interior (f '' s) := by
  refine Subset.antisymm (interior_maximal (image_mono interior_subset)
    (open_image isOpen_interior (h.cont.mono interior_subset) (h.inj.mono interior_subset))) ?_
  let g := invFunOn f s
  have hg : LeftInvOn g f s := h.inj.leftInvOn_invFunOn
  have hc : ContinuousOn g (f '' s) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨f '' (s ∩ t), ((hs.inter_right ht).image_of_continuousOn
      (h.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx, by rw [← hg hx]; exact hy⟩, rfl⟩, mem_image_of_mem _ hx⟩
    · rintro ⟨⟨x, ⟨hx, ht⟩, rfl⟩, h'⟩
      exact ⟨show g (f x) ∈ t by rwa [hg hx], h'⟩
  have hi : InjOn g (f '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    rw [hg hx, hg hy] at he
    rw [he]
  have hm : g '' interior (f '' s) ⊆ s := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    rwa [hg hx]
  have ho := open_image isOpen_interior (hc.mono interior_subset) (hi.mono interior_subset)
  intro y hy
  obtain ⟨x, hx, hxy⟩ := interior_subset hy
  exact ⟨g y, interior_maximal hm ho (mem_image_of_mem _ hy), by rw [← hxy, hg hx]⟩

public theorem Chart.image_frontier (hs : IsCompact s) (h : Chart s f) :
    f '' frontier s = frontier (f '' s) := by
  rw [hs.isClosed.frontier_eq, (hs.image_of_continuousOn h.cont).isClosed.frontier_eq,
    ← h.image_interior hs]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rintro ⟨z, hz, he⟩
    exact hn (h.inj (interior_subset hz) hx he ▸ hz)
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun hi ↦ hn (mem_image_of_mem _ hi)⟩, rfl⟩

public theorem Chart.jordan (hs : Body s) (h : Chart (frontier s) f) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (f '' frontier s)ᶜ ∧ frontier U = f '' frontier s ∧ frontier V = f '' frontier s := by
  obtain ⟨e, _, he, _, _⟩ := hs.round
  have hm : MapsTo e.symm (sphere 0 1) (frontier s) := by
    rw [← he]; rintro _ ⟨x, hx, rfl⟩; simpa
  have hc := h.cont.comp e.symm.continuous.continuousOn hm
  have hi := h.inj.comp e.symm.injective.injOn hm
  have hj := MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation _
    (continuousOn_iff_continuous_domRestrict.mp hc) (injOn_iff_injective.mp hi)
  have eq : e.symm '' sphere 0 1 = frontier s := by
    rw [← he, ← image_comp]
    simp
  rwa [range_domRestrict, image_comp, eq] at hj

private theorem avoid {k : Set ℂ} (hk : IsCompact k) (hv : IsPreconnected v)
    (hb : ¬ Bornology.IsBounded v) (ha : Disjoint v (frontier k)) :
    Disjoint (frontier v) (interior k) := by
  have he : v ⊆ kᶜ := by
    have hc : v ⊆ kᶜ ∪ interior k := by
      intro x hx
      by_cases h : x ∈ k
      · exact Or.inr (Classical.byContradiction fun hn ↦ disjoint_left.mp ha hx
          (by rw [hk.isClosed.frontier_eq]; exact ⟨h, hn⟩))
      · exact Or.inl h
    exact (hv.subset_or_subset hk.isClosed.isOpen_compl isOpen_interior
      (disjoint_left.mpr fun _ hx hi ↦ hx (interior_subset hi)) hc).resolve_right
        (fun h ↦ hb (hk.isBounded.subset (h.trans interior_subset)))
  have hh : closure v ⊆ (interior k)ᶜ := closure_minimal
    (he.trans (compl_subset_compl.mpr interior_subset)) isOpen_interior.isClosed_compl
  exact disjoint_left.mpr fun _ hx ↦ hh hx.1

private theorem Chart.regular (hs : Body s) (h : Chart s f) :
    closure (interior (f '' s)) = f '' s := by
  have h₀ := (hs.convex.closure_interior_eq_closure_of_nonempty_interior hs.full).trans
    hs.comp.isClosed.closure_eq
  refine Subset.antisymm (closure_minimal interior_subset
    (hs.comp.image_of_continuousOn h.cont).isClosed) ?_
  rw [← h.image_interior hs.comp]
  have he : ContinuousOn f (closure (interior s)) := h₀.symm ▸ h.cont
  simpa only [h₀] using he.image_closure

/-- Let $s,t \subseteq \mathbb C$ be compact convex sets with nonempty interiors. Suppose
$f : \mathbb C \to \mathbb C$ is a chart on each set and is injective on
$\partial s \cup \partial t$. Let $v \subseteq \mathbb C$ be unbounded, preconnected and
disjoint from $f(\partial s \cup \partial t)$. Suppose $\partial s \setminus \partial t$
is nonempty and $f$ maps both $\partial s \setminus \partial t$ and
$\partial t \setminus \partial s$ into $\partial v$.
Then $f$ is a chart on $s \cup t$: it is continuous and injective there, and a single constant
bounds distortion in both directions from each point to all sufficiently close points of the
union. -/
public theorem paste_chord (hs : Body s) (ht : Body t) (hf : Chart s f) (hg : Chart t f)
    (hi : InjOn f (frontier s ∪ frontier t)) (hv : IsPreconnected v) (hb : ¬ Bornology.IsBounded v)
    (ha : Disjoint v (f '' (frontier s ∪ frontier t)))
    (hr : f '' (frontier s \ frontier t) ⊆ frontier v)
    (hl : f '' (frontier t \ frontier s) ⊆ frontier v)
    (hn : (frontier s \ frontier t).Nonempty) : Chart (s ∪ t) f := by
  have ks := hs.comp.image_of_continuousOn hf.cont
  have kt := ht.comp.image_of_continuousOn hg.cont
  have ds := avoid ks hv hb (by
    rw [← hf.image_frontier hs.comp]
    exact ha.mono_right (image_mono subset_union_left))
  have dt := avoid kt hv hb (by
    rw [← hg.image_frontier ht.comp]
    exact ha.mono_right (image_mono subset_union_right))
  have aux {p q : Set ℂ} (hq : IsCompact q)
      (hh : Chart q f) (hsub : f '' (frontier p \ frontier q) ⊆ frontier v)
      (hd : Disjoint (frontier v) (interior (f '' q)))
      (hi' : InjOn f (frontier p ∪ frontier q)) {x y : ℂ} (hx : x ∈ frontier p)
      (hy : y ∈ q) (he : f x = f y) : x = y := by
    by_cases hx' : x ∈ frontier q
    · exact hh.inj (hq.isClosed.frontier_subset hx') hy he
    have hfv := hsub (mem_image_of_mem _ (show x ∈ frontier p \ frontier q from ⟨hx, hx'⟩))
    have hy' : y ∈ frontier q := by
      rw [hq.isClosed.frontier_eq]
      refine ⟨hy, fun hy' ↦ disjoint_left.mp hd hfv ?_⟩
      rw [he, ← hh.image_interior hq]
      exact mem_image_of_mem _ hy'
    exact hi' (.inl hx) (.inr hy') he
  have hi' : InjOn f (frontier t ∪ frontier s) := by rwa [union_comm]
  have cross {x y : ℂ} (hx : x ∈ s) (hy : y ∈ t) (he : f x = f y) : x = y := by
    by_cases hx' : x ∈ frontier s
    · exact aux ht.comp hg hr dt hi hx' hy he
    have hx'' : x ∈ interior s := by
      rw [hs.comp.isClosed.frontier_eq] at hx'
      exact Classical.byContradiction fun h ↦ hx' ⟨hx, h⟩
    have miss {u} (hu : u ∈ interior s) : f u ∉ frontier (f '' t) := by
      rw [← hg.image_frontier ht.comp]
      rintro ⟨w, hw, hw'⟩
      have hwu := aux hs.comp hf hl ds hi' hw (interior_subset hu) hw'
      by_cases hw' : w ∈ frontier s
      · exact hw'.2 (hwu.symm ▸ hu)
      exact disjoint_left.mp ds (hl (mem_image_of_mem _ ⟨hw, hw'⟩))
        (by rw [hwu, ← hf.image_interior hs.comp]; exact mem_image_of_mem _ hu)
    have inside {u} (hu : u ∈ interior s) (hm : f u ∈ f '' t) : f u ∈ interior (f '' t) := by
      by_contra hn
      exact miss hu (by rw [kt.isClosed.frontier_eq]; exact ⟨hm, hn⟩)
    have hc := hs.convex.interior.isPreconnected.image f (hf.cont.mono interior_subset)
    have sub : f '' interior s ⊆ interior (f '' t) := by
      refine hc.subset_of_closure_inter_subset isOpen_interior
        ⟨_, ⟨x, hx'', rfl⟩, inside hx'' ⟨y, hy, he.symm⟩⟩ ?_
      rintro _ ⟨hm, u, hu, rfl⟩
      exact inside hu (closure_minimal interior_subset kt.isClosed hm)
    rw [hf.image_interior hs.comp] at sub
    have all : f '' s ⊆ f '' t := (hf.regular hs) ▸
      (closure_minimal (sub.trans interior_subset) kt.isClosed)
    obtain ⟨w, hw, hnw⟩ := hn
    obtain ⟨z, hz, hz'⟩ := all (mem_image_of_mem _ (hs.comp.isClosed.frontier_subset hw))
    have hwz := aux ht.comp hg hr dt hi hw hz hz'.symm
    have hwint : w ∈ interior t := by
      rw [ht.comp.isClosed.frontier_eq] at hnw
      exact Classical.byContradiction fun h ↦ hnw ⟨hwz.symm ▸ hz, h⟩
    exact (disjoint_left.mp dt (hr (mem_image_of_mem _ ⟨hw, hnw⟩))
      (by rw [← hg.image_interior ht.comp]; exact mem_image_of_mem _ hwint)).elim
  refine Chart.paste hs.comp.isClosed ht.comp.isClosed hf hg ?_
  rintro x (hx | hx) y (hy | hy) he
  · exact hf.inj hx hy he
  · exact cross hx hy he
  · exact (cross hy hx he.symm).symm
  · exact hg.inj hx hy he

end MathlibExt.Geometry.PlanarFilling
