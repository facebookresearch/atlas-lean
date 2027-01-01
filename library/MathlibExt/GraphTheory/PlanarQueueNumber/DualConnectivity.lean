/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.FaceDual
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Connectivity and boundary uniqueness of the augmented geometric dual -/

namespace PlanarQueueNumber.Geometry.Faces

open Set Filter SimpleGraph Relation
open scoped Topology

private abbrev Reach {V : Type*} [DecidableEq V] {G : SimpleGraph V} (f : V → ℝ × ℝ) :=
  ReflTransGen (Dual.step (dartLeft (G := G) f) (dartRight f)) none

private theorem unreachable_across {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) {a b c : V} (h : EmptyTri f G a b c)
    (hn : ¬ Reach f (some (cellOf h))) :
    ∃ d, ∃ hd : EmptyTri f G b a d, ¬ Reach f (some (cellOf hd)) := by
  have hl := leftOf_eq_some hs hgp h
  let e : G.Dart := ⟨(a,b),h.2.1⟩
  have step : Dual.step (dartLeft f) (dartRight f) (leftOf G f b a) (some (cellOf h)) :=
    ⟨e,Or.inr ⟨hl,rfl⟩⟩
  have hr : ¬ Reach f (leftOf G f b a) := fun q => hn (q.tail step)
  cases he : leftOf G f b a with
  | none => exact (hr (he ▸ ReflTransGen.refl)).elim
  | some t =>
    obtain ⟨d,hd,heq⟩ := triangle_of_leftOf_some he
    exact ⟨d,hd,fun q => hr (he ▸ (heq ▸ q))⟩

private theorem unreachable_near_side {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) {a b c : V} (h : EmptyTri f G a b c)
    (hn : ¬ Reach f (some (cellOf h))) {p : ℝ × ℝ} (hv : p ∉ range f)
    (hp : p ∈ segment ℝ (f a) (f b)) : ∀ᶠ q in 𝓝 p, q ∈ carrier {t : Cell G f | ¬ Reach f
      (some t)} := by
  obtain ⟨d,hd,hnd⟩ := unreachable_across hs hgp h hn
  have ne (v : V) : p ≠ f v := fun he => hv ⟨_,he.symm⟩
  have hl := eventually_mem_face_side ((orient_eq f a b c) ▸ h.1) hp (ne a) (ne b)
  have hr := eventually_mem_face_side ((orient_eq f b a d) ▸ hd.1)
    (segment_symm ℝ (f a) (f b) ▸ hp) (ne b) (ne a)
  filter_upwards [hl,hr] with q hq hq'
  apply mem_carrier_iff.mpr
  by_cases he : 0 ≤ orient (f a) (f b) q
  · exact ⟨a,b,c,h,hn,hq he⟩
  · exact ⟨b,a,d,hd,hnd,hq' (by unfold orient at he ⊢; linarith)⟩

/-- **Connectivity of the geometric dual.** In a finite separated general-position drawing, all
empty faces are reachable from the exterior by steps across shared sides; a missing opposite
triangle represents the exterior. -/
public theorem dual_connected {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) (x : Option (Cell G f)) :
    ReflTransGen (Dual.step (dartLeft f) (dartRight f)) none x := by
  classical
  let S := {t : Cell G f | ¬ Reach f (some t)}
  let U := carrier S
  have hcompact : IsCompact U := isCompact_carrier S
  have near {p : ℝ × ℝ} (hp : p ∈ U) (hv : p ∉ range f) : U ∈ 𝓝 p := by
    obtain ⟨a,b,c,h,hs',ht⟩ := mem_carrier_iff.mp hp
    rcases interior_or_side h.1.ne' ht with hi | he | he | he
    · filter_upwards [isOpen_interior.mem_nhds hi] with q hq
      exact mem_carrier_iff.mpr ⟨a,b,c,h,hs',interior_subset hq⟩
    · exact unreachable_near_side hs hgp h hs' hv he
    · exact unreachable_near_side hs hgp h.cyclic (cellOf_cyclic h ▸ hs') hv he
    · have hh : cellOf h.cyclic.cyclic = cellOf h := (cellOf_cyclic _).trans (cellOf_cyclic h)
      exact unreachable_near_side hs hgp h.cyclic.cyclic (hh ▸ hs') hv he
  have hfin := finite_range f
  have rank₂ : 1 < Module.rank ℝ (ℝ × ℝ) := Module.one_lt_rank_of_one_lt_finrank (by
    rw [Module.finrank_prod]; norm_num)
  have con := (hfin.countable.isConnected_compl_of_one_lt_rank rank₂).isPreconnected
  obtain ⟨p,hp⟩ := nonempty_compl.mpr (hcompact.union hfin.isCompact).ne_univ
  have hex : ((range f)ᶜ ∩ Uᶜ).Nonempty := ⟨p,fun h => hp (Or.inr h),fun h => hp (Or.inl h)⟩
  have hall : (range f)ᶜ ⊆ Uᶜ := by
    apply con.subset_of_closure_inter_subset hcompact.isClosed.isOpen_compl hex
    rw [closure_compl]
    exact fun q h hq => h.1 (mem_interior_iff_mem_nhds.mpr (near hq h.2))
  cases x with
  | none => exact ReflTransGen.refl
  | some t =>
    obtain ⟨s,a,b,c,h,rfl⟩ := t
    by_contra hn
    obtain ⟨z,hz⟩ := h.interior_nonempty
    have hv : z ∉ range f := by rintro ⟨v,rfl⟩; exact h.2.2.2.2 v hz
    exact hall hv (mem_carrier_iff.mpr ⟨a,b,c,h,hn,interior_subset hz⟩)

/-- **Uniqueness from dart incidences.** The mod-two boundary given by the dart incidences
determines every set of empty faces omitting the exterior in a finite separated general-position
drawing. -/
public theorem geometric_boundary_injective {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {A B : Set (Option (Cell G f))}
    (ha : none ∉ A) (hb : none ∉ B)
    (he : Dual.boundary (dartLeft f) (dartRight f) A = Dual.boundary (dartLeft f) (dartRight f) B) :
    A = B := Dual.eq_of_boundary_eq (dual_connected hs hgp) ha hb he

end PlanarQueueNumber.Geometry.Faces
