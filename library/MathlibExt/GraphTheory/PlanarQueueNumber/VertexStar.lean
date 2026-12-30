/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.TripodSplit

/-! # Face labels around a vertex away from a cut -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph

private noncomputable def sector {V : Type*} [Fintype V] (f : V → ℝ × ℝ) (u b w : V) : Finset V :=
    by
  classical
  exact Finset.univ.filter fun x => 0 < Orient f u b x ∧ 0 < Orient f u x w

private theorem mem_sector {V : Type*} [Fintype V] {f : V → ℝ × ℝ} {u b w x : V} :
    x ∈ sector f u b w ↔ 0 < Orient f u b x ∧ 0 < Orient f u x w := by classical simp [sector]

private theorem sector_smaller {V : Type*} [Fintype V] {f : V → ℝ × ℝ} {u b c w : V}
    (hbw : 0 < Orient f u b w) (hbc : 0 < Orient f u b c) (hcw : 0 < Orient f u c w) :
    (sector f u c w).card < (sector f u b w).card := by
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro x hx
    obtain ⟨hcx,hxw⟩ := mem_sector.mp hx
    apply mem_sector.mpr
    refine ⟨?_,hxw⟩
    have he : Orient f u c w * Orient f u b x =
        Orient f u b c * Orient f u x w + Orient f u b w * Orient f u c x := by
      simp only [Orient,cross,Prod.fst_sub,Prod.snd_sub]; ring
    exact (mul_pos_iff_of_pos_left hcw).mp (he ▸ add_pos (mul_pos hbc hxw) (mul_pos hbw hcx))
  · intro he
    have hc : c ∈ sector f u c w := he ▸ mem_sector.mpr ⟨hbc,hcw⟩
    have hh := (mem_sector.mp hc).1
    simp [Orient,cross] at hh

private theorem across {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    {A : Set (Option (Cell G f))} {u v : V} (hu : u ∉ (edgeCut A).support) (h : G.Adj u v) :
    leftOf G f u v ∈ A ↔ leftOf G f v u ∈ A := by
  by_contra he
  exact hu ((show (edgeCut A).Adj u v from ⟨h,he⟩).mem_support_left)

private theorem across_sector {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {A : Set (Option (Cell G f))} {u : V} (hu : u ∉ (edgeCut A).support) :
    ∀ n b w, (sector f u b w).card = n → G.Adj u b → G.Adj u w → 0 < Orient f u b w →
      (leftOf G f u b ∈ A ↔ leftOf G f u w ∈ A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b w hn hub huw hbw
    have ep : EdgeCompatible f = (fun H => CrossingFree H f) := funext
      fun _ => propext edgeCompatible_iff
    obtain ⟨c,hc,first⟩ := exists_emptyTri_left_first hgp (ep.symm ▸ hm) hub ⟨w,hbw⟩
    have hs := separated_of_free hgp.1 hm.prop
    have h₁ := leftOf_eq_some hs hgp hc
    have h₂ := leftOf_eq_some hs hgp hc.cyclic.cyclic
    rw [cellOf_cyclic hc.cyclic,cellOf_cyclic hc] at h₂
    have mid : leftOf G f u b ∈ A ↔ leftOf G f u c ∈ A := by
      rw [across hu hc.2.2.2.1.symm,h₁,h₂]
    by_cases hwc : w = c
    · exact hwc ▸ mid
    have hcw := first w huw hbw hwc
    exact mid.trans (ih _ (hn ▸ sector_smaller hbw hc.1 hcw) c w rfl hc.2.2.2.1.symm huw hcw)

/-- **Face membership around a vertex.** In a finite maximal general-position drawing, the left
faces at any two edges directed out of a vertex have the same membership in $A$ if no cut edge is
incident to that vertex. -/
public theorem star_membership {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {A : Set (Option (Cell G f))} {u b w : V} (hu : u ∉ (edgeCut A).support)
    (hb : G.Adj u b) (hw : G.Adj u w) : leftOf G f u b ∈ A ↔ leftOf G f u w ∈ A := by
  let finiteV : Fintype V := Fintype.ofFinite V
  by_cases he : b = w
  · rw [he]
  rcases lt_or_gt_of_ne (orient_ne_zero hgp hb.ne he hw.ne) with h | h
  · have h' : 0 < Orient f u w b := by rw [orient_swap_bc]; linarith
    exact (across_sector hgp hm hu _ _ _ rfl hw hb h').symm
  · exact across_sector hgp hm hu _ _ _ rfl hb hw h

/-- **Region edge graph.** The graph on the same vertex type formed by edges incident to at least
one face of $A$. Its support is the vertex set of the region, for a bounded collection of
triangular faces. -/
@[expose] public def regionGraph {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (A : Set (Option (Cell G f))) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (leftOf G f u v ∈ A ∨ leftOf G f v u ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **Incidence at an interior vertex.** Every edge at a region vertex off the boundary belongs to
the region, so its other endpoint also belongs to the region's vertex set. -/
public theorem interior_step {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {A : Set (Option (Cell G f))} {u w : V} (vu : u ∈ (regionGraph A).support)
    (hu : u ∉ (edgeCut A).support) (hw : G.Adj u w) : (regionGraph A).Adj u w := by
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨b,hb⟩ := vu
  have hsel : leftOf G f u b ∈ A := hb.2.elim id (across hu hb.1).mpr
  exact ⟨hw,Or.inl ((star_membership hgp hm hu hb.1 hw).mp hsel)⟩

/-- **Exclusion of an exterior root.** A root with an incident exterior face cannot be an interior
vertex of a bounded region. -/
public theorem root_exclusion {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {A : Set (Option (Cell G f))} (ha : none ∉ A) {r w : V} (h : G.Adj r w)
    (he : leftOf G f r w = none ∨ leftOf G f w r = none) (hr : r ∈ (regionGraph A).support) :
    r ∈ (edgeCut A).support := by
  let finiteV : Fintype V := Fintype.ofFinite V
  by_contra hn
  have hin := (interior_step hgp hm hr hn h).2
  have hl := hin.elim id (across hn h).mpr
  have hright := (across hn h).mp hl
  rcases he with he | he
  · exact ha (he ▸ hl)
  · exact ha (he ▸ hright)

end PlanarQueueNumber.Geometry.Faces
