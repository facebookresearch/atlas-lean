/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LeafPowerRecognitionDefs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Building a leaf root on a subdivided spine

First attach a path of length `F` for each anchor index to its position on the spine. The
second layer of paths ends at the vertices of the recognition instance. Attachment points
need not be distinct.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction

open SimpleGraph

private theorem lower_dist {V : Type} {G : SimpleGraph V} (h : G.Connected) (p : V → ℕ)
    (hp : ∀ x y, G.Adj x y → p y ≤ p x + 1) (x y : V) : p y ≤ p x + G.dist x y := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist x y
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    rw [Walk.length_cons]
    have := hp a b hab
    omega

private theorem spine_dist {D : ℕ} (i j : Fin (D + 1)) :
    (pathGraph (D + 1)).dist i j = (i.val - j.val) + (j.val - i.val) := by
  have hc := (isTree_pathGraph_add_one D).connected
  have bound (x y : Fin (D + 1)) (h : x.val ≤ y.val) :
      (pathGraph (D + 1)).dist x y = y.val - x.val := by
    have hlo := lower_dist hc Fin.val (fun _ _ he => by have := pathGraph_adj.mp he; omega) x y
    apply le_antisymm _ (by omega)
    induction y using WellFounded.induction (measure (fun z : Fin (D + 1) => z.val)).wf with
    | h y ih =>
      by_cases he : x = y
      · simp [he]
      let z : Fin (D + 1) := ⟨y.val - 1, by omega⟩
      have hz : z.val = y.val - 1 := rfl
      have hadj : (pathGraph (D + 1)).Adj z y := pathGraph_adj.mpr (.inl (by omega))
      have htri := hc.dist_triangle (u := x) (v := z) (w := y)
      have hstep := dist_eq_one_iff_adj.mpr hadj
      have ih' := ih z (show z.val < y.val by omega) (by omega)
      omega
  rcases le_total i.val j.val with h | h
  · rw [bound i j h]; omega
  · rw [dist_comm, bound j i h]; omega

namespace Pendant

variable {V I : Type} (G : SimpleGraph V) (base : I → V) (len : I → ℕ)

private abbrev Chain := Σ i : I, Fin (len i)
private abbrev Vertex := V ⊕ Chain len

private def prev : Chain len → Vertex (V := V) len
  | ⟨i, ⟨0, _⟩⟩ => .inl (base i)
  | ⟨i, ⟨k + 1, hk⟩⟩ => .inr ⟨i, ⟨k, by omega⟩⟩

private theorem prev_ne (z : Chain len) : prev base len z ≠ .inr z := by
  rcases z with ⟨i, ⟨_ | k, hk⟩⟩ <;> simp [prev, Fin.ext_iff]

private inductive Step : Vertex (V := V) len → Vertex (V := V) len → Prop
  | old {v w} (h : G.Adj v w) : Step (.inl v) (.inl w)
  | up (z : Chain len) : Step (prev base len z) (.inr z)
  | down (z : Chain len) : Step (.inr z) (prev base len z)

private def extend : SimpleGraph (Vertex (V := V) len) where
  Adj := Step G base len
  symm := by
    constructor
    rintro _ _ (h | z | z)
    · exact .old h.symm
    · exact .down z
    · exact .up z
  loopless := by
    constructor
    intro x hx
    have hne : ∀ x y, Step G base len x y → x ≠ y := by
      rintro _ _ (h | z | z)
      · exact fun he => h.ne (Sum.inl.inj he)
      · exact prev_ne base len z
      · exact (prev_ne base len z).symm
    exact hne x x hx rfl

private def inclusion : G →g extend G base len where
  toFun := Sum.inl
  map_rel' h := Step.old h

private theorem chain_induction (P : Vertex (V := V) len → Prop)
    (old : ∀ v, P (.inl v)) (step : ∀ z, P (prev base len z) → P (.inr z)) : ∀ x, P x := by
  rintro (v | ⟨i, ⟨k, hk⟩⟩)
  · exact old v
  induction k with
  | zero => exact step _ (old (base i))
  | succ k ih => exact step _ (ih (by omega))

private theorem tree [Finite V] [Finite I] (ht : G.IsTree) : (extend G base len).IsTree := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite I
  let E := extend G base len
  obtain ⟨v⟩ := ht.connected.nonempty
  have hc : E.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl v, ?_⟩
    refine chain_induction base len _ (fun w => (ht.connected v w).map (inclusion G base len)) ?_
    exact fun z ih => ih.trans (show E.Adj (prev base len z) (.inr z) from Step.up z).reachable
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let f : Sym2 V → Sym2 (Vertex (V := V) len) := Sym2.map Sum.inl
  let g : Chain len → Sym2 (Vertex (V := V) len) := fun z => s(prev base len z, Sum.inr z)
  have sub : E.edgeSet ⊆ (f '' G.edgeSet) ∪ (g '' Set.univ) := by
    rintro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      change Step G base len x y → _
      rintro (h | z | z)
      · exact Or.inl ⟨_, G.mem_edgeSet.mpr h, rfl⟩
      · exact Or.inr ⟨z, Set.mem_univ _, rfl⟩
      · exact Or.inr ⟨z, Set.mem_univ _, Sym2.eq_swap⟩
  have bound : E.edgeSet.ncard ≤ G.edgeSet.ncard + Nat.card (Chain len) := by
    rw [← Set.ncard_univ (Chain len)]
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_image_le) (Set.ncard_image_le)))
  change E.edgeSet.ncard + 1 ≤ Nat.card (V ⊕ Chain len)
  rw [Nat.card_sum, ← ht.ncard_edgeSet_add_one]
  omega

private def tip (pos : ∀ i, 0 < len i) (i : I) : Vertex (V := V) len :=
  .inr ⟨i, ⟨len i - 1, by have := pos i; omega⟩⟩

private theorem tip_injective (pos : ∀ i, 0 < len i) :
    Function.Injective (tip (V := V) len pos) := by
  intro i j h
  exact congrArg Sigma.fst (Sum.inr.inj h)

private theorem chain_bound (hc : (extend G base len).Connected)
    (i : I) (k : ℕ) (hk : k < len i) :
    (extend G base len).dist (.inl (base i)) (.inr ⟨i, ⟨k, hk⟩⟩) ≤ k + 1 := by
  have hstep : (extend G base len).dist (prev base len ⟨i, ⟨k, hk⟩⟩) (.inr ⟨i, ⟨k, hk⟩⟩) = 1 :=
    dist_eq_one_iff_adj.mpr (Step.up _)
  induction k with
  | zero => exact le_of_eq hstep
  | succ k ih =>
    have hk' : k < len i := by omega
    have he : (extend G base len).dist (prev base len ⟨i, ⟨k, hk'⟩⟩) (.inr ⟨i, ⟨k, hk'⟩⟩) = 1 :=
      dist_eq_one_iff_adj.mpr (Step.up _)
    exact hc.dist_triangle.trans (Nat.add_le_add (ih hk' he) hstep.le)

private theorem tip_dist (hc : G.Connected) (he : (extend G base len).Connected)
    (pos : ∀ i, 0 < len i) (i j : I) (hne : i ≠ j) :
    (extend G base len).dist (tip len pos i) (tip len pos j) =
      len i + len j + G.dist (base i) (base j) := by
  classical
  let E := extend G base len
  have bound (k : I) : E.dist (.inl (base k)) (tip len pos k) ≤ len k := by
    have hk := pos k
    exact (chain_bound G base len he k (len k - 1) (by omega)).trans (by omega)
  apply le_antisymm
  · have hold : E.dist (.inl (base i)) (.inl (base j)) ≤ G.dist (base i) (base j) :=
      (inclusion G base len).dist_le (hc _ _)
    have hi := bound i
    rw [dist_comm] at hi
    have hj := bound j
    have h₁ := he.dist_triangle (u := tip len pos i) (v := .inl (base i)) (w := .inl (base j))
    have h₂ := he.dist_triangle (u := tip len pos i) (v := .inl (base j)) (w := tip len pos j)
    dsimp only [E] at hi hj hold
    omega
  -- This function changes by at most one per edge, attaining the proposed distance.
  let f : Vertex (V := V) len → ℕ := Sum.elim
    (fun v => len i + G.dist (base i) v)
    (fun z => if z.1 = i then len i - (z.2.val + 1)
      else len i + G.dist (base i) (base z.1) + (z.2.val + 1))
  have along (z : Chain len) :
      f (.inr z) ≤ f (prev base len z) + 1 ∧ f (prev base len z) ≤ f (.inr z) + 1 := by
    rcases z with ⟨k, ⟨_ | r, hr⟩⟩ <;> by_cases h : k = i
    · subst k; simp [prev, f]; omega
    · simp [prev, f, h]; omega
    · subst k; simp [prev, f]; omega
    · simp [prev, f, h]; omega
  have step : ∀ x y, E.Adj x y → f y ≤ f x + 1 := by
    rintro _ _ (h | z | z)
    · rename_i v w
      have htri := hc.dist_triangle (u := base i) (v := v) (w := w)
      rw [dist_eq_one_iff_adj.mpr h] at htri
      dsimp [f]
      omega
    · exact (along z).1
    · exact (along z).2
  have h := lower_dist he f step (tip len pos i) (tip len pos j)
  have hi := pos i
  have hj := pos j
  simp only [tip, f, Sum.elim_inr, ↓reduceIte, hne.symm] at h ⊢
  omega

private theorem tip_leaf (pos : ∀ i, 0 < len i) (i : I) :
    ((extend G base len).neighborSet (tip len pos i)).Subsingleton := by
  let z : Chain len := ⟨i, ⟨len i - 1, by have := pos i; omega⟩⟩
  have only : ∀ x y, Step G base len x y → x = Sum.inr z → y = prev base len z := by
    rintro _ _ (h | w | w) he
    · cases he
    · rcases w with ⟨j, ⟨_ | k, hk⟩⟩
      · cases he
      · have hji := congrArg Sigma.fst (Sum.inr.inj he)
        change j = i at hji
        subst j
        have heq := congrArg (fun x : Chain len => x.2.val) (Sum.inr.inj he)
        change k = len i - 1 at heq
        omega
    · rw [Sum.inr.inj he]
  intro u hu v hv
  exact (only _ _ hu rfl).trans (only _ _ hv rfl).symm

private theorem leaves [Nontrivial V] (hc : G.Connected) (pos : ∀ i, 0 < len i)
    (cover : ∀ v, (G.neighborSet v).Subsingleton → v ∈ Set.range base)
    (x : Vertex (V := V) len) :
    ((extend G base len).neighborSet x).Subsingleton ↔ x ∈ Set.range (tip len pos) := by
  constructor
  · intro hx
    cases x with
    | inl v =>
      have hv : (G.neighborSet v).Subsingleton := by
        intro a ha b hb
        exact Sum.inl.inj (hx (show Step G base len (.inl v) (.inl a) from .old ha)
          (show Step G base len (.inl v) (.inl b) from .old hb))
      obtain ⟨i, rfl⟩ := cover v hv
      obtain ⟨u, hu⟩ := hc.preconnected.exists_adj_of_nontrivial (base i)
      have he := hx (show Step G base len (.inl (base i)) (.inl u) from .old hu)
        (show Step G base len (.inl (base i)) (.inr ⟨i, ⟨0, pos i⟩⟩) from Step.up ⟨i, ⟨0, pos i⟩⟩)
      cases he
    | inr z =>
      rcases z with ⟨i, ⟨k, hk⟩⟩
      by_cases he : k + 1 < len i
      · have h := hx (show Step G base len (.inr ⟨i, ⟨k, hk⟩⟩) _ from Step.down ⟨i, ⟨k, hk⟩⟩)
          (show Step G base len (.inr ⟨i, ⟨k, hk⟩⟩) (.inr ⟨i, ⟨k+1, he⟩⟩) from
            Step.up ⟨i, ⟨k+1, he⟩⟩)
        cases k <;> simp [prev, Fin.ext_iff] at h
        omega
      · exact ⟨i, by simp [tip, Fin.ext_iff]; omega⟩
  · rintro ⟨i, rfl⟩
    exact tip_leaf G base len pos i

end Pendant

private theorem transport {g : LeafPowerRecognitionInstance} {V : Type} [Finite V]
    (G : SimpleGraph V) (ht : G.IsTree) (f : Fin g.1 → V) (θ : ℕ)
    (hi : Function.Injective f)
    (hleaf : ∀ x, (G.neighborSet x).Subsingleton ↔ x ∈ Set.range f)
    (hadj : ∀ i j, i ≠ j → ((Graph g).Adj i j ↔ G.dist (f i) (f j) ≤ θ)) :
    LeafPowerRecognitionFeasible g := by
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let iso := Iso.map e G
  have ht' := iso.isTree_iff.mp ht
  refine ⟨_, _, e ∘ f, θ, ht'.isAcyclic, ht'.connected.preconnected, e.injective.comp hi, ?_, ?_⟩
  · intro x
    obtain ⟨v, rfl⟩ := e.surjective x
    have adj (a b : V) : (G.map e).Adj (e a) (e b) ↔ G.Adj a b := iso.map_adj_iff
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := (hleaf v).mp fun {a} ha {b} hb =>
        e.injective (h ((adj v a).mpr ha) ((adj v b).mpr hb))
      exact ⟨i, rfl⟩
    · rintro ⟨i, he⟩ x hx y hy
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      have hv := (hleaf v).mpr ⟨i, e.injective he⟩
      exact congrArg e (hv ((adj v a).mp hx) ((adj v b).mp hy))
  · intro i j hij
    rw [hadj i j hij]
    change _ ↔ (G.map e).dist (iso (f i)) (iso (f j)) ≤ θ
    rw [iso.dist_eq]

open Pendant

/-- A graph has an unweighted leaf root if its vertices can be assigned to `a` centers with
positive arm lengths as follows. The centers all receive vertices and their positions on
`0, …, D` cover both ends, with `D > 0`. Two distinct vertices are adjacent exactly when
the sum of their arms, plus `2 * F` and the distance between positions for distinct centers,
is at most `θ`, where `F` is a positive integer. -/
theorem feasible_of_spine {g : LeafPowerRecognitionInstance} {a D F θ : ℕ}
    (p : Fin a → Fin (D + 1)) (center : Fin g.1 → Fin a) (arm : Fin g.1 → ℕ)
    (hD : 0 < D) (hF : 0 < F) (hzero : ∃ i, (p i).val = 0) (hend : ∃ i, (p i).val = D)
    (hc : Function.Surjective center) (ha : ∀ i, 0 < arm i)
    (hadj : ∀ i j, i ≠ j → ((Graph g).Adj i j ↔
      arm i + arm j + (if center i = center j then 0 else
        2 * F + ((p (center i)).val - (p (center j)).val) +
          ((p (center j)).val - (p (center i)).val)) ≤ θ)) :
    LeafPowerRecognitionFeasible g := by
  let P := pathGraph (D + 1)
  let L : Fin a → ℕ := fun _ => F
  have pos : ∀ i, 0 < L i := fun _ => hF
  let T := extend P p L
  let c : Fin a → Vertex (V := Fin (D + 1)) L := tip L pos
  have ht := isTree_pathGraph_add_one D
  have hT : T.IsTree := tree P p L ht
  have hU := tree T (c ∘ center) arm hT
  have : Nontrivial (Fin (D + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Vertex (V := Fin (D + 1)) L) :=
    Function.Injective.nontrivial (f := @Sum.inl (Fin (D + 1)) (Chain L)) Sum.inl_injective
  have cover : ∀ v, (P.neighborSet v).Subsingleton → v ∈ Set.range p := by
    intro v hv
    by_cases h : v.val = 0
    · obtain ⟨i, hi⟩ := hzero
      exact ⟨i, Fin.ext (hi.trans h.symm)⟩
    by_cases h' : v.val = D
    · obtain ⟨i, hi⟩ := hend
      exact ⟨i, Fin.ext (hi.trans h'.symm)⟩
    let u : Fin (D + 1) := ⟨v.val - 1, by omega⟩
    let w : Fin (D + 1) := ⟨v.val + 1, by omega⟩
    have hu : P.Adj v u := pathGraph_adj.mpr (.inr (by dsimp [u]; omega))
    have hw : P.Adj v w := pathGraph_adj.mpr (.inl rfl)
    have he := congrArg Fin.val (hv hu hw)
    dsimp [u, w] at he
    omega
  have cover' : ∀ v, (T.neighborSet v).Subsingleton → v ∈ Set.range (c ∘ center) := by
    intro v hv
    obtain ⟨k, rfl⟩ := (leaves P p L ht.connected pos cover v).mp hv
    obtain ⟨i, rfl⟩ := hc k
    exact ⟨i, rfl⟩
  refine transport _ hU _ θ (tip_injective arm ha)
    (leaves T (c ∘ center) arm hT.connected ha cover') ?_
  intro i j hij
  rw [hadj i j hij, tip_dist T (c ∘ center) arm hT.connected hU.connected ha i j hij]
  simp only [Function.comp_apply]
  split
  · rename_i he
    rw [he, dist_self]
  · rename_i hne
    have hd := tip_dist P p L ht.connected hT.connected pos _ _ hne
    change T.dist (c (center i)) (c (center j)) = F + F + _ at hd
    rw [hd, spine_dist]
    omega

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction
