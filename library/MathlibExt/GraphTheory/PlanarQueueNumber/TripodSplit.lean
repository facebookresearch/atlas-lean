/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.TripodChains

/-! # Splitting a filled cycle along three forest legs from a rainbow face -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set

-- The three directed edges of a positively oriented triangular face are graph edges.
public theorem tripodSideAdj {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ} {v : Fin 3 → V}
    (h : EmptyTri f G (v 0) (v 1) (v 2)) (i : Fin 3) : G.Adj (v i) (v (i+1)) := by
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

/-- **Splitting a region along a forest tripod.** Given a filled simple cycle split into three
arcs and a rainbow face in its filling, take three monochromatic forest legs to the contacts.
Assume the legs stay in the filling with no parent-boundary edge, and any central side on the
parent belongs to its corresponding arc. Then the three closed child walks bound disjoint face
sets which, with the one central face, partition the parent. The empty or backtracking cases need
no separate definition of a region. -/
public theorem split_by_forest_tripod {V : Type*} [Finite V] [DecidableEq V] {f : V → ℝ × ℝ}
    {G M : SimpleGraph V} (hgp : GeneralPosition f) (hmax : Maximal (fun H => CrossingFree H f) G)
    {s t : Fin 3 → V} (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i))
    (hp : (parentWalk P).IsCycle) (center : EmptyTri f G (t 0) (t 1) (t 2))
    {A : Set (Option (Cell G f))} (ha : none ∉ A) (hb : edgeCut A =
      (parentWalk P).toSubgraph.spanningCoe)
    (ht : some (cellOf center) ∈ A) (color : V → Fin 3) (rainbow : ∀ i, color (t i) = i)
    (tree : M.IsAcyclic) (mono : ∀ u v, M.Adj u v → color u = color v) (legs : ∀ i, walkChain
      (Q i) ≤ M)
    (internal : ∀ i u v, (walkChain (Q i)).Adj u v → leftOf G f u v ∈ A ∨ leftOf G f v u ∈ A)
    (off : ∀ i u v, (edgeCut A).Adj u v → ¬ (walkChain (Q i)).Adj u v)
    (sides : ∀ i u v, (edgeCut A).Adj u v → (edge (t i) (t (i+1))).Adj u v → (walkChain
      (P i)).Adj u v) :
    ∃ B : Fin 3 → Set (Option (Cell G f)),
      (∀ i, none ∉ B i ∧ edgeCut (B i) = walkChain (childWalk P Q (tripodSideAdj center) i)) ∧
      A = {some (cellOf center)} ∪ (B 0 ∪ (B 1 ∪ B 2)) ∧
      (∀ i, some (cellOf center) ∉ B i) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, B i ⊂ A := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let K i := walkChain (childWalk P Q (tripodSideAdj center) i)
  let E (i : Fin 3) := edge (t i) (t (i+1))
  have hs := separated_of_free hgp.1 hmax.prop
  have exist (i : Fin 3) := (existsUnique_face_set hgp hmax (walkChain_le (childWalk P Q
    (tripodSideAdj center) i)) (even_walkChain _)).exists
  choose B hB using exist
  have splitEdges (i : Fin 3) {u v : V} (h : (K i).Adj u v) :
      (walkChain (Q i)).Adj u v ∨ (walkChain (P i)).Adj u v ∨ (walkChain (Q (i+1))).Adj u v ∨
        (E i).Adj u v := by
    simp only [K,child_chain,symmDiff_def,sup_adj,sdiff_adj] at h
    change _ ∨ _ ∨ _ ∨ (edge _ _).Adj _ _
    tauto
  have arcLe (i : Fin 3) : walkChain (P i) ≤ edgeCut A := by
    rw [hb,← walkChain_of_trail hp.isTrail]; exact (arc_chain_partition P hp).1 i
  have pairs := (arc_chain_partition P hp).2
  have insideArc {u v : V} (hadj : (edgeCut A).Adj u v) : leftOf G f u v ∈ A ∨ leftOf G f v u ∈ A :=
    by
    have h := hadj.2
    tauto
  have insideSide (i : Fin 3) {u v : V} (hside : (E i).Adj u v) : leftOf G f u v ∈ A ∨ leftOf G f v
    u ∈ A := by
    have hmem : u ∈ (cellOf center).val ∧ v ∈ (cellOf center).val := by
      rcases (edge_adj .. |>.mp hside).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> fin_cases i <;> simp
        [cellOf]
    rcases (cell_incident_iff hs hgp hside.ne).mp hmem with h | h
    · exact Or.inl (h ▸ ht)
    · exact Or.inr (h ▸ ht)
  have inside (i : Fin 3) (u v : V) (hadj : (K i).Adj u v) : leftOf G f u v ∈ A ∨ leftOf G f v u ∈
    A := by
    rcases splitEdges i hadj with h | h | h | h
    · exact internal _ _ _ h
    · exact insideArc (arcLe _ h)
    · exact internal _ _ _ h
    · exact insideSide i h
  have arcOnly (i : Fin 3) {u v : V} (houter : (edgeCut A).Adj u v) (h : (K i).Adj u v) :
      (walkChain (P i)).Adj u v := by
    rcases splitEdges i h with h | h | h | h
    · exact (off _ _ _ houter h).elim
    · exact h
    · exact (off _ _ _ houter h).elim
    · exact sides _ _ _ houter h
  have nonArc (i : Fin 3) {u v : V} (houter : ¬ (edgeCut A).Adj u v) (h : (K i).Adj u v) :
      M.Adj u v ∨ (E i).Adj u v := by
    rcases splitEdges i h with h | h | h | h
    · exact Or.inl (legs _ h)
    · exact (houter (arcLe _ h)).elim
    · exact Or.inl (legs _ h)
    · exact Or.inr h
  have forest (i j : Fin 3) (hij : i ≠ j) : ((K i ⊔ K j) \ edgeCut A).IsAcyclic := by
    apply (acyclic_rainbow_sides tree color mono t rainbow hij).anti
    intro u v h
    rw [sdiff_adj,sup_adj] at h
    rcases h.1 with hi | hj
    · exact Or.inl (nonArc i h.2 hi)
    · rcases nonArc j h.2 hj with hm | he
      · exact Or.inl (Or.inl hm)
      · exact Or.inr he
  have bnd : edgeCut A = symmDiff (edgeCut {some (cellOf center)}) (symmDiff (K 0) (symmDiff (K 1)
    (K 2))) := by
    rw [hb,← walkChain_of_trail hp.isTrail,triangular_cut hs hgp]
    exact tripod_chain_sum P Q (tripodSideAdj center)
  have hBK (i) : edgeCut (B i) = K i := (hB i).2
  have result := split_triangle_region hs hgp ha hp hb B (fun i => (hB i).1) (cellOf center) ht
    (fun i u v he => inside i u v (hBK i ▸ he))
    (fun i j hij u v h₁ h₂ h₃ => pairs i j hij u v (arcOnly i h₁ (hBK i ▸ h₂))
      (arcOnly j h₁ (hBK j ▸ h₃))) (fun i j hij => by rw [hBK,hBK]; exact forest i j hij)
    (by simpa only [hBK] using bnd)
  refine ⟨B,hB,result.1,result.2.1,result.2.2,fun i => lt_of_le_of_ne ?_ ?_⟩
  · rw [result.1]
    fin_cases i <;> intro x hx <;> simp_all [Set.mem_union]
  · exact fun h => result.2.1 i (h ▸ ht)

end PlanarQueueNumber.Geometry.Faces
