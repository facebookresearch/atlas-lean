/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.ContactWalks

/-! # Boundary colors, transitions, and orientation of a three-arc cycle -/

namespace PlanarQueueNumber

open SimpleGraph List Set

-- The vertices of a nontrivial closed walk's edge graph are exactly those in its cyclic word.
public theorem support_cycle_word {V : Type*} {G : SimpleGraph V} {r : V} {p : G.Walk r r}
    (hp : p.IsCycle)
    {x : V} : x ∈ p.toSubgraph.spanningCoe.support ↔ x ∈ p.support.dropLast := by
  have hw : x ∈ p.support ↔ x ∈ p.support.dropLast := by
    conv_lhs => rw [← p.dropLast_support_concat,List.mem_append,List.mem_singleton]
    refine ⟨fun h => h.elim id (fun e => ?_),Or.inl⟩
    rw [e,← p.support_dropLast hp.not_nil]; exact Walk.start_mem_support _
  rw [← hw]
  constructor
  · rintro ⟨y,h⟩; exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h)
  · intro h
    obtain ⟨e,he,hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp h
    induction e using Sym2.ind with
    | _ u v =>
      have ha : p.toSubgraph.spanningCoe.Adj u v := Subgraph.mem_edgeSet.mp
        (p.mem_edges_toSubgraph.mpr he)
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        first
        | exact ha.mem_support_left
        | exact ha.mem_support_right

-- A vertex in one of the three disjoint blocks has exactly that block's color.
public theorem boundary_colors {V : Type*} (R : Fin 3 → List V) (hn : (R 0 ++ R 1 ++ R 2).Nodup) :
    ∃ color : V → Fin 3, ∀ i v, v ∈ R i → color v = i := by
  classical
  simp only [List.nodup_append,List.mem_append] at hn
  refine ⟨fun x => if x ∈ R 0 then 0 else if x ∈ R 1 then 1 else 2,?_⟩
  intro i v hv
  fin_cases i
  · change v ∈ R 0 at hv; simp [hv]
  · change v ∈ R 1 at hv
    have h : v ∉ R 0 := fun h => hn.1.2.2 _ h _ hv rfl
    simp [h,hv]
  · have h : v ∉ R 0 := fun h => hn.2.2 _ (Or.inl h) _ hv rfl
    have h' : v ∉ R 1 := fun h => hn.2.2 _ (Or.inr h) _ hv rfl
    simp [h,h']

private theorem chain_if_mono {V : Type*} {R S : V → V → Prop} : ∀ {w : List V}, w.IsChain R →
    (∀ a ∈ w, ∀ b ∈ w, R a b → S a b) → w.IsChain S := by
  intro w hw h
  induction w with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.isChain_cons.mp hw
    apply List.isChain_cons.mpr
    exact ⟨fun b hb => h _ List.mem_cons_self _ (List.mem_cons_of_mem _ (List.mem_of_mem_head? hb))
      (ha b hb),
      ih hl (fun x hx y hy => h _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy))⟩

/-- **Unique two-color boundary edge.** A three-block cyclic coloring has exactly one zero-one
edge in the represented graph. -/
public theorem unique_boundary_door {V : Type*} {K : SimpleGraph V} {R : Fin 3 → List V}
    (rep : Represents K (R 0 ++ R 1 ++ R 2)) (hne : ∀ i, R i ≠ []) (color : V → Fin 3)
    (paint : ∀ i x, x ∈ R i → color x = i) : ∃! e : Sym2 V, e ∈ K.edgeSet ∧ e.map color = s(0,1) :=
      by
  classical
  let a i := (R i).getLast (hne i)
  let b i := (R i).head (hne i)
  let door := s(a 0,b 1)
  have ca i : color (a i) = i := paint i _ (List.getLast_mem _)
  have cb i : color (b i) = i := paint i _ (List.head_mem _)
  let H : SimpleGraph V := {
    Adj x y := K.Adj x y ∧ (s(color x,color y) = s(0,1) → s(x,y) = door)
    symm := ⟨fun x y h => ⟨h.1.symm,fun e => Sym2.eq_swap.trans (h.2 (Sym2.eq_swap.trans e))⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hk := (rim_three hne).mp ((rep.2.2 K).mpr le_rfl)
  have hle : K ≤ H := by
    apply (rep.2.2 H).mp
    apply (rim_three hne).mpr
    constructor
    · intro i; apply chain_if_mono (hk.1 i)
      intro x hx y hy he
      refine ⟨he,fun h => ?_⟩
      rw [paint i x hx,paint i y hy,Sym2.eq_iff] at h
      fin_cases i <;> simp at h
    · intro i
      refine ⟨hk.2 i,?_⟩
      change s(color (a i),color (b (i+1))) = s(0,1) → s(a i,b (i+1)) = door
      rw [ca,cb,Sym2.eq_iff]; fin_cases i <;> simp [door]
  refine ⟨door,⟨K.mem_edgeSet.mpr (hk.2 0),?_⟩,?_⟩
  · change s(color (a 0),color (b 1)) = _; rw [ca,cb]
  · intro e he
    induction e using Sym2.ind with
    | _ u v => exact (hle (K.mem_edgeSet.mp he.1)).2 he.2

private theorem rotate_blocks {V : Type*} {K : SimpleGraph V} {a b c : List V} (h : Represents K
    (a ++ b ++ c)) :
    Represents K (b++c++a) := by
  rw [List.append_assoc] at h
  exact (represents_swap (u := a) (v := b++c)).mp h

/-- **Orienting three boundary arcs.** The three arc lists may be put into any specified cyclic
order of colors. If their order is reversed, reverse all three blocks as well, so they still
present the same graph. -/
public theorem orient_arcs {V : Type*} {K : SimpleGraph V} (R : Fin 3 → List V)
    (hr : Represents K (R 0 ++ R 1 ++ R 2)) (π : Fin 3 → Fin 3) (hi : Function.Injective π) :
    ∃ rev : Bool, let A := fun i => if rev then (R (π i)).reverse else R (π i)
                  Represents K (A 0 ++ A 1 ++ A 2) := by
  have forward := rotate_blocks hr
  have forward' := rotate_blocks forward
  have back : Represents K ((R 2).reverse ++ (R 1).reverse ++ (R 0).reverse) := by
    simpa [List.reverse_append,List.append_assoc] using (represents_reverse.mpr hr)
  have back' := rotate_blocks back
  have back'' := rotate_blocks back'
  have ne01 := hi.ne (by decide : (0 : Fin 3) ≠ 1)
  have ne02 := hi.ne (by decide : (0 : Fin 3) ≠ 2)
  have ne12 := hi.ne (by decide : (1 : Fin 3) ≠ 2)
  dsimp only
  generalize π 0 = i at *; generalize π 1 = j at *; generalize π 2 = k at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | contradiction
    | exact ⟨false,hr⟩
    | exact ⟨false,forward⟩
    | exact ⟨false,forward'⟩
    | exact ⟨true,back⟩
    | exact ⟨true,back'⟩
    | exact ⟨true,back''⟩

end PlanarQueueNumber
