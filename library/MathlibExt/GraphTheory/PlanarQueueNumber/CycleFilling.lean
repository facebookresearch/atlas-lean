/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.FaceSweep

/-! # Every even subgraph bounds a unique set of empty faces -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph

private noncomputable def remaining {V : Type*} [Fintype V] {f : V → ℝ × ℝ} (C : SweepChart f)
    (K : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => ∃ u v, K.Adj u v ∧ C.x u < C.x v ∧ C.key u v ≤ C.key e.1 e.2

private theorem mem_remaining {V : Type*} [Fintype V] {f : V → ℝ × ℝ} {C : SweepChart f}
    {K : SimpleGraph V} {e : V × V} : e ∈ remaining C K ↔
    ∃ u v, K.Adj u v ∧ C.x u < C.x v ∧ C.key u v ≤ C.key e.1 e.2 := by
  classical
  simp [remaining]

private theorem minimum_edge {V : Type*} [Finite V] {f : V → ℝ × ℝ} (C : SweepChart f)
    {K : SimpleGraph V} (h : K ≠ ⊥) : ∃ a b, K.Adj a b ∧ C.x a < C.x b ∧
    ∀ u v, K.Adj u v → C.x u < C.x v → C.key a b ≤ C.key u v := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let P := Finset.univ.filter (fun e : V × V => K.Adj e.1 e.2 ∧ C.x e.1 < C.x e.2)
  have non : P.Nonempty := by
    obtain ⟨a,b,hab⟩ : ∃ u v, K.Adj u v := by
      by_contra! hempty
      exact h (eq_bot_iff_forall_not_adj.mpr hempty)
    rcases lt_or_gt_of_ne (C.inj.ne hab.ne) with hx | hx
    · exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,hx⟩⟩
    · exact ⟨(b,a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab.symm,hx⟩⟩
  obtain ⟨⟨a,b⟩,hp,hm⟩ := P.exists_min_image (fun e => C.key e.1 e.2) non
  obtain ⟨hadj,hx⟩ := (Finset.mem_filter.mp hp).2
  exact ⟨a,b,hadj,hx,fun u v hu hxu => hm (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hxu⟩)⟩

private theorem flip_decreases {V : Type*} [Fintype V] [DecidableEq V] {f : V → ℝ × ℝ}
    (C : SweepChart f) {K G : SimpleGraph V} (hs : Separated G f) (hgp : GeneralPosition f)
    {a b c : V} (hab : K.Adj a b) (hx : C.x a < C.x b)
    (hmin : ∀ u v, K.Adj u v → C.x u < C.x v → C.key a b ≤ C.key u v)
    (hc : EmptyTri f G a b c) (hxc : C.x a < C.x c) (hk : C.key a b < C.key a c) :
    (remaining C (symmDiff K (edgeCut {some (cellOf hc)}))).card < (remaining C K).card := by
  classical
  let T := edgeCut ({some (cellOf hc)} : Set (Option (Cell G f)))
  have hT {u v : V} : T.Adj u v ↔
      u ≠ v ∧ (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) := by
    simpa only [T,cellOf,Finset.mem_insert,Finset.mem_singleton] using
      (edgeCut_singleton_adj (t := cellOf hc) (u := u) (v := v) hs hgp)
  have later {u v : V} (hedge : (symmDiff K T).Adj u v) (huv : C.x u < C.x v) :
      C.key a b < C.key u v := by
    rw [symmDiff_def,sup_adj,sdiff_adj,sdiff_adj] at hedge
    rcases hedge with ⟨hold,hout⟩ | ⟨hnew,hout⟩
    · refine lt_of_le_of_ne (hmin u v hold huv) (fun heq => ?_)
      obtain ⟨rfl,rfl⟩ := C.edge_key_inj hgp hx huv heq
      exact hout (hT.mpr ⟨hab.ne,Or.inl rfl,Or.inr (Or.inl rfl)⟩)
    · obtain ⟨hne,hu,hv⟩ := hT.mp hnew
      rcases hu with rfl | rfl | rfl
      · rcases hv with h | rfl | rfl
        · exact (hne h.symm).elim
        · exact (hout hab).elim
        · exact hk
      · exact Prod.Lex.left _ _ hx
      · exact Prod.Lex.left _ _ hxc
  have least : (a,b) ∈ remaining C K := mem_remaining.mpr ⟨a,b,hab,hx,le_rfl⟩
  have missing : (a,b) ∉ remaining C (symmDiff K T) := by
    intro hem
    obtain ⟨u,v,h,huv,hle⟩ := mem_remaining.mp hem
    exact (later h huv).not_ge hle
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro e hemi
    obtain ⟨u,v,h,huv,hle⟩ := mem_remaining.mp hemi
    exact mem_remaining.mpr ⟨a,b,hab,hx,(later h huv).le.trans hle⟩
  · exact fun heq => missing (heq ▸ least)

/-- **Unique filling of an even subgraph.** In a finite maximal crossing-free general-position
drawing, each even subgraph is the cut of exactly one set of faces omitting the exterior. In
particular this applies to cycle graphs. -/
public theorem existsUnique_face_set {V : Type*} [Finite V] [DecidableEq V] {G K : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    (hK : K ≤ G) (he : EvenDegrees K) : ∃! A : Set (Option (Cell G f)), none ∉ A ∧ edgeCut A = K :=
      by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨C⟩ := exists_sweepChart hgp.1
  have hs := separated_of_free hgp.1 hm.prop
  suffices hex : ∀ n (L : SimpleGraph V), (remaining C L).card = n → L ≤ G → EvenDegrees L →
      ∃ A : Set (Option (Cell G f)), none ∉ A ∧ edgeCut A = L by
    obtain ⟨A,hA,hcut⟩ := hex _ K rfl hK he
    exact ⟨A,⟨hA,hcut⟩,fun B hB => edgeCut_injective hs hgp hB.1 hA (hB.2.trans hcut.symm)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hn hl heven
    by_cases hz : L = ⊥
    · exact ⟨∅,Set.notMem_empty _,hz ▸ eq_bot_iff_forall_not_adj.mpr (by simp [edgeCut])⟩
    obtain ⟨a,b,hab,hx,hmin⟩ := minimum_edge C hz
    obtain ⟨c,hc,hxc,hkey⟩ := C.forward_face hgp hm hl heven hab hx hmin
    let S : Set (Option (Cell G f)) := {some (cellOf hc)}
    have hS : none ∉ S := by simp [S]
    let L' := symmDiff L (edgeCut S)
    have lt : (remaining C L').card < n := hn ▸ flip_decreases C hs hgp hab hx hmin hc hxc hkey
    have hsub : L' ≤ G := by
      intro u v h
      change (symmDiff L (edgeCut S)).Adj u v at h
      rw [symmDiff_def,sup_adj,sdiff_adj,sdiff_adj] at h
      exact h.elim (fun e => hl e.1) (fun e => e.1.1)
    obtain ⟨B,hB,hcut⟩ := ih _ lt L' rfl hsub (even_symmetricDifference heven
      (even_faceCut hs hgp hS))
    refine ⟨symmDiff B S,?_,?_⟩
    · rw [Set.mem_symmDiff]; tauto
    · rw [edgeCut_symmDiff,hcut]
      exact (symmDiff_assoc L _ _).trans (by rw [symmDiff_self,symmDiff_bot])

end PlanarQueueNumber.Geometry.Faces
