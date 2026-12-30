/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NNIDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NNI DISTANCE belongs to NP

This module proves `nniDistance_mem_NP`: the decision problem `nniDistanceDec` of
`CSLibExt.Complexity.NPComplete.NNIDistanceDefs` belongs to `Cslib.Complexity.NP`.

A certificate for an instance `(m, T₁, T₂, K)` holds

* for each of the two trees, a table of pairs `(v, d)` of a vertex and a number, in which every
  vertex occurs and every vertex other than `0` has a neighbor with a smaller number;
* a list of at most `K` nearest neighbor interchanges, each given by the two edges `ub` and `vc`
  that it replaces by `uc` and `vb`;
* a table of pairs of vertices, the isomorphism from the tree that these interchanges make of `T₁`
  to `T₂`.

If the trees of a yes-instance have `n` vertices, it has a certificate with at most `n ^ 2`
interchanges: at most `n ^ 2` interchanges lead from any unrooted binary tree with `n` vertices to
any other with the same taxa (derived here).
-/

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance

open SimpleGraph
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MetaMathlibExt.Complexity.NPComplete.TBRDistance (TreeData IsPhyloTree toTree)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems

variable {V W X : Type}

/-! ### Nearest neighbor interchanges on a fixed vertex set -/

/-- `G` is a tree in which the vertices `ℓ x` have degree one and all others degree three. -/
private structure Binary (ℓ : X → V) (G : SimpleGraph V) : Prop where
  tree : G.IsTree
  one : ∀ x, (G.neighborSet (ℓ x)).ncard = 1
  three : ∀ v, v ∉ Set.range ℓ → (G.neighborSet v).ncard = 3

/-- `b` is a neighbor of `u` other than `v`, and `c` a neighbor of `v` other than `u`, for an edge
`uv` of `G`: the condition for the nni operation `nniSwap G u v b c`. -/
private structure Move (G : SimpleGraph V) (u v b c : V) : Prop where
  uv : G.Adj u v
  ub : G.Adj u b
  vc : G.Adj v c
  bv : b ≠ v
  cu : c ≠ u

private theorem swap_adj {G : SimpleGraph V} {u v b c x y : V} :
    (nniSwap G u v b c).Adj x y ↔ (G.Adj x y ∧ s(x, y) ≠ s(u, b) ∧ s(x, y) ≠ s(v, c)) ∨
      ((s(x, y) = s(u, c) ∨ s(x, y) = s(v, b)) ∧ x ≠ y) := by
  simp only [nniSwap, sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, ne_eq]

private theorem swap_adj_of_ne {G : SimpleGraph V} {u v b c x : V} (hu : x ≠ u) (hv : x ≠ v)
    (hb : x ≠ b) (hc : x ≠ c) (y : V) : (nniSwap G u v b c).Adj x y ↔ G.Adj x y := by
  rw [swap_adj]
  grind

private theorem edge_ne {x y a b : V} (hx : x ≠ a) (hy : y ≠ a) : s(x, y) ≠ s(a, b) := fun e =>
  (Sym2.eq_iff.1 e).elim (fun h => hx h.1) fun h => hy h.2

private theorem no_triangle {G : SimpleGraph V} (hG : G.IsAcyclic) {a b c : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) : ¬ G.Adj a c := fun hac => by
  classical
  exact hG.cliqueFree_three {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

private theorem ncard_swap {G : SimpleGraph V} {u v b c : V} (hG : G.IsAcyclic)
    (h : Move G u v b c) (w : V) :
    ((nniSwap G u v b c).neighborSet w).ncard = (G.neighborSet w).ncard := by
  have huc : ¬ G.Adj u c := no_triangle hG h.uv h.vc
  have hvb : ¬ G.Adj v b := no_triangle hG h.uv.symm h.ub
  have hbc : b ≠ c := fun e => hvb (e ▸ h.vc)
  have h1 := h.uv.ne
  have h2 := h.ub.ne
  have h3 := h.vc.ne
  have h4 := h.bv
  have h5 := h.cu
  have key : ∀ (a d : V), a ∉ G.neighborSet w → d ∈ G.neighborSet w →
      (nniSwap G u v b c).neighborSet w = insert a (G.neighborSet w \ {d}) →
      ((nniSwap G u v b c).neighborSet w).ncard = (G.neighborSet w).ncard :=
    fun a d ha hd e => by rw [e, Set.ncard_exchange ha hd]
  by_cases hwu : w = u
  · subst hwu
    refine key c b huc h.ub (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  by_cases hwv : w = v
  · subst hwv
    refine key b c hvb h.vc (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  by_cases hwb : w = b
  · subst hwb
    refine key v u (fun e => hvb e.symm) h.ub.symm (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  by_cases hwc : w = c
  · subst hwc
    refine key u v (fun e => huc e.symm) h.vc.symm (Set.ext fun y => ?_)
    simp only [mem_neighborSet, swap_adj, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  congr 1
  ext y
  simp only [mem_neighborSet, swap_adj]
  grind

private theorem Move.binary [Finite V] {ℓ : X → V} {G : SimpleGraph V} {u v b c : V}
    (h : Move G u v b c) (hG : Binary ℓ G) : Binary ℓ (nniSwap G u v b c) := by
  refine ⟨?_, fun x => by rw [ncard_swap hG.tree.isAcyclic h, hG.one],
    fun w hw => by rw [ncard_swap hG.tree.isAcyclic h, hG.three w hw]⟩
  have h1 := h.uv.ne
  have h4 := h.bv
  have h5 := h.cu
  have huv : (nniSwap G u v b c).Adj u v := swap_adj.2 (by have := h.uv; grind)
  have huc : (nniSwap G u v b c).Adj u c := swap_adj.2 (by grind)
  have hvb : (nniSwap G u v b c).Adj v b := swap_adj.2 (by grind)
  have hreach : ∀ x y, G.Adj x y → (nniSwap G u v b c).Reachable x y := by
    intro x y hxy
    by_cases e₁ : s(x, y) = s(u, b)
    · rcases Sym2.eq_iff.1 e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv.reachable.trans hvb.reachable
      · exact (huv.reachable.trans hvb.reachable).symm
    by_cases e₂ : s(x, y) = s(v, c)
    · rcases Sym2.eq_iff.1 e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv.symm.reachable.trans huc.reachable
      · exact (huv.symm.reachable.trans huc.reachable).symm
    exact (swap_adj.2 (Or.inl ⟨hxy, e₁, e₂⟩)).reachable
  have hconn : (nniSwap G u v b c).Connected := by
    have := hG.tree.connected.nonempty
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hG.tree.connected.preconnected x y
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (hreach _ _ hxy).trans ih
  have hE := hG.tree.ncard_edgeSet_add_one
  have hsub : (nniSwap G u v b c).edgeSet ⊆
      (G.edgeSet \ {s(u, b), s(v, c)}) ∪ {s(u, c), s(v, b)} := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, swap_adj, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
  have hle : (nniSwap G u v b c).edgeSet.ncard ≤ G.edgeSet.ncard := by
    have h₁ := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h₂ := Set.ncard_union_le (G.edgeSet \ {s(u, b), s(v, c)}) {s(u, c), s(v, b)}
    have h₃ := Set.ncard_insert_le s(u, c) {s(v, b)}
    rw [Set.ncard_singleton] at h₃
    have h₄ : ({s(u, b), s(v, c)} : Set (Sym2 V)).ncard = 2 := Set.ncard_pair (by grind)
    have h₅ : ({s(u, b), s(v, c)} : Set (Sym2 V)) ⊆ G.edgeSet := by
      rintro e (rfl | rfl)
      exacts [h.ub, h.vc]
    have h₆ := Set.ncard_sdiff_add_ncard_of_subset h₅ (Set.toFinite _)
    omega
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at hge
  exact isTree_iff_connected_and_card.2 ⟨hconn, by rw [Nat.card_coe_set_eq]; omega⟩

/-- `Moves G k H`: `k` nni operations turn `G` into `H`. -/
private inductive Moves : SimpleGraph V → ℕ → SimpleGraph V → Prop
  | refl (G : SimpleGraph V) : Moves G 0 G
  | step {G H : SimpleGraph V} {k : ℕ} {u v b c : V} (h : Move G u v b c)
      (hs : Moves (nniSwap G u v b c) k H) : Moves G (k + 1) H

private theorem Moves.trans {K : SimpleGraph V} {l : ℕ} :
    ∀ {G H : SimpleGraph V} {k : ℕ}, Moves G k H → Moves H l K → Moves G (k + l) K
  | _, _, _, .refl _, h' => by rwa [Nat.zero_add]
  | _, _, _, .step hm hs, h' => by rw [Nat.succ_add]; exact .step hm (hs.trans h')

private theorem Moves.binary [Finite V] {ℓ : X → V} :
    ∀ {G H : SimpleGraph V} {k : ℕ}, Moves G k H → Binary ℓ G → Binary ℓ H
  | _, _, _, .refl _, hG => hG
  | _, _, _, .step hm hs, hG => hs.binary (hm.binary hG)

private theorem Move.reverse {G : SimpleGraph V} {u v b c : V}
    (h : Move G u v b c) (hG : G.IsAcyclic) :
    Move (nniSwap G u v b c) u v c b ∧ nniSwap (nniSwap G u v b c) u v c b = G := by
  have huc : ¬ G.Adj u c := no_triangle hG h.uv h.vc
  have hvb : ¬ G.Adj v b := no_triangle hG h.uv.symm h.ub
  have h1 := h.uv.ne
  have h2 := h.ub.ne
  have h3 := h.vc.ne
  have h4 := h.bv
  have h5 := h.cu
  refine ⟨⟨swap_adj.2 (by have := h.uv; grind), swap_adj.2 (by grind), swap_adj.2 (by grind),
    h3.symm, h2.symm⟩, ?_⟩
  ext x y
  have hub := h.ub
  have hvc := h.vc
  have e₁ : s(x, y) = s(u, b) → G.Adj x y := fun e => by
    rw [← mem_edgeSet, e]; exact h.ub
  have e₂ : s(x, y) = s(v, c) → G.Adj x y := fun e => by
    rw [← mem_edgeSet, e]; exact h.vc
  have e₃ : s(x, y) = s(u, c) → ¬ G.Adj x y := fun e => by
    rw [← mem_edgeSet, e]; exact huc
  have e₄ : s(x, y) = s(v, b) → ¬ G.Adj x y := fun e => by
    rw [← mem_edgeSet, e]; exact hvb
  have e₅ : G.Adj x y → x ≠ y := fun e => e.ne
  simp only [swap_adj]
  tauto

private theorem Moves.symm [Finite V] {ℓ : X → V} :
    ∀ {G H : SimpleGraph V} {k : ℕ}, Moves G k H → Binary ℓ G → Moves H k G
  | _, _, _, .refl _, _ => .refl _
  | _, _, _, .step hm hs, hG => by
    obtain ⟨hr, e⟩ := hm.reverse hG.tree.isAcyclic
    exact (hs.symm (hm.binary hG)).trans (.step hr (by rw [e]; exact .refl _))

/-- An isomorphism carries an nni operation to the nni operation at the image vertices. -/
private theorem exists_swap_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u v b c : W) : ∃ e' : nniSwap G (e.symm u) (e.symm v) (e.symm b) (e.symm c) ≃g
      nniSwap H u v b c, ∀ x, e' x = e x := by
  obtain ⟨u, rfl⟩ := e.surjective u
  obtain ⟨v, rfl⟩ := e.surjective v
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  refine ⟨⟨e.toEquiv, fun {x y} => ?_⟩, fun _ => rfl⟩
  simp only [RelIso.coe_fn_toEquiv, swap_adj, e.map_adj_iff, Sym2.eq_iff, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, e.symm_apply_apply]

private theorem Moves.transport {ℓ : X → V} {ℓ' : X → W} {H K : SimpleGraph W} {k : ℕ}
    (h : Moves H k K) {G : SimpleGraph V} (e : G ≃g H) (he : ∀ x, e (ℓ x) = ℓ' x) :
    ∃ G', Moves G k G' ∧ ∃ e' : G' ≃g K, ∀ x, e' (ℓ x) = ℓ' x := by
  induction h generalizing G with
  | refl => exact ⟨G, .refl _, e, he⟩
  | @step H K k u v b c hm _ ih =>
    have ha : ∀ x y, H.Adj x y → G.Adj (e.symm x) (e.symm y) := fun x y h =>
      e.symm.map_adj_iff.2 h
    have hm' : Move G (e.symm u) (e.symm v) (e.symm b) (e.symm c) :=
      ⟨ha _ _ hm.uv, ha _ _ hm.ub, ha _ _ hm.vc, fun h => hm.bv (e.symm.injective h),
        fun h => hm.cu (e.symm.injective h)⟩
    obtain ⟨e₁, he₁⟩ := exists_swap_iso e u v b c
    obtain ⟨G', hG', e', he'⟩ := ih e₁ fun x => by rw [he₁, he]
    exact ⟨G', .step hm' hG', e', he'⟩

/-! ### Pulling a leaf towards the finished part -/

private theorem Binary.not_leaf {ℓ : X → V} {G : SimpleGraph V} (hG : Binary ℓ G) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) : v ∉ Set.range ℓ := by
  rintro ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (hG.one x)
  have h₁ : a ∈ ({c} : Set V) := hc ▸ ha
  have h₂ : b ∈ ({c} : Set V) := hc ▸ hb
  exact hab (h₁.trans h₂.symm)

private theorem Binary.exists_third {ℓ : X → V} {G : SimpleGraph V} (hG : Binary ℓ G) {v : V}
    (hv : v ∉ Set.range ℓ) (a b : V) : ∃ c, G.Adj v c ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, h⟩ := Set.ncard_eq_three.1 (hG.three v hv)
  have hx : G.Adj v x := by rw [← mem_neighborSet, h]; simp
  have hy : G.Adj v y := by rw [← mem_neighborSet, h]; simp
  have hz : G.Adj v z := by rw [← mem_neighborSet, h]; simp
  by_contra hc
  have hne : ∀ c, G.Adj v c → c = a ∨ c = b := fun c hvc => by
    by_contra h'
    exact hc ⟨c, hvc, not_or.1 h'⟩
  rcases hne x hx with rfl | rfl <;> rcases hne y hy with rfl | rfl <;>
    rcases hne z hz with rfl | rfl <;> contradiction

/-- The finished part `F` with end `p`: every edge that leaves `F` ends at `p`, and at most one
neighbor of `p` lies outside `F`. -/
private structure Grown (G : SimpleGraph V) (F : Set V) (p : V) : Prop where
  notMem : p ∉ F
  closed : ∀ a ∈ F, ∀ b, G.Adj a b → b ∈ insert p F
  single : ∀ b b', G.Adj p b → G.Adj p b' → b ∉ F → b' ∉ F → b = b'

private theorem Grown.congr {G G' : SimpleGraph V} {F : Set V} {p : V} (hF : Grown G F p)
    (h : ∀ a ∈ insert p F, ∀ b, G'.Adj a b ↔ G.Adj a b) : Grown G' F p :=
  ⟨hF.notMem, fun a ha b hb => hF.closed a ha b ((h a (Set.mem_insert_of_mem _ ha) b).1 hb),
    fun b b' hb hb' => hF.single b b' ((h p (Set.mem_insert _ _) b).1 hb)
      ((h p (Set.mem_insert _ _) b').1 hb')⟩

/-- Along a path `p, w, …, x` that leaves the finished part, one nni operation for each vertex
between `w` and `x` makes `x` a neighbor of `w` and keeps every edge at the finished part. -/
private theorem exists_pull [Finite V] {ℓ : X → V} {F : Set V} {p w x : V} (l : List V) :
    ∀ {G : SimpleGraph V}, Binary ℓ G → Grown G F p → w ∉ F →
      (p :: w :: (l ++ [x])).IsChain G.Adj → (p :: w :: (l ++ [x])).Nodup →
      ∃ G' k, k ≤ l.length ∧ Moves G k G' ∧
        (∀ a ∈ insert p F, ∀ b, G'.Adj a b ↔ G.Adj a b) ∧ G'.Adj w x := by
  induction l with
  | nil =>
    intro G _ _ _ hc _
    simp only [List.nil_append, List.isChain_cons_cons] at hc
    exact ⟨G, 0, le_rfl, .refl _, fun _ _ _ => Iff.rfl, hc.2.1⟩
  | cons y l ih =>
    intro G hG hF hwF hc hn
    obtain ⟨z, r, hzr⟩ : ∃ z r, l ++ [x] = z :: r := by cases l <;> simp
    simp only [List.cons_append, hzr, List.isChain_cons_cons, List.nodup_cons, List.mem_cons,
      not_or] at hc hn
    obtain ⟨hpw, hwy, hyz, hr⟩ := hc
    obtain ⟨⟨hpw', hpy, hpz, hpr⟩, ⟨hwy', hwz, hwr⟩, ⟨hyz', hyr⟩, hzr', hrn⟩ := hn
    have hw : w ∉ Set.range ℓ := hG.not_leaf hpw.symm hwy hpy
    obtain ⟨b, hb, hbp, hby⟩ := hG.exists_third hw p y
    have hm : Move G w y b z := ⟨hwy, hb, hyz, hby, Ne.symm hwz⟩
    have out : ∀ a c, G.Adj a c → a ∉ insert p F → c ≠ p → c ∉ insert p F := by
      rintro a c hac ha hcp (rfl | hcF)
      · exact hcp rfl
      · exact ha (hF.closed c hcF a hac.symm)
    have hw₁ : w ∉ insert p F := by simp [Ne.symm hpw', hwF]
    have hy₁ := out w y hwy hw₁ (Ne.symm hpy)
    have hz₁ := out y z hyz hy₁ (Ne.symm hpz)
    have hb₁ := out w b hb hw₁ hbp
    have frozen : ∀ a ∈ insert p F, ∀ c, (nniSwap G w y b z).Adj a c ↔ G.Adj a c :=
      fun a ha => swap_adj_of_ne (fun e => hw₁ (e ▸ ha)) (fun e => hy₁ (e ▸ ha))
        (fun e => hb₁ (e ▸ ha)) fun e => hz₁ (e ▸ ha)
    have hc' : (p :: w :: (l ++ [x])).IsChain (nniSwap G w y b z).Adj := by
      rw [hzr, List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨(frozen p (Set.mem_insert _ _) w).2 hpw, swap_adj.2 (Or.inr ⟨Or.inl rfl, hwz⟩),
        hr.imp_of_mem_imp fun a c ha hc hac => swap_adj.2 (Or.inl ⟨hac, ?_, ?_⟩)⟩
      · have h : w ∉ z :: r := by simp [hwz, hwr]
        exact edge_ne (fun e => h (e ▸ ha)) fun e => h (e ▸ hc)
      · have h : y ∉ z :: r := by simp [hyz', hyr]
        exact edge_ne (fun e => h (e ▸ ha)) fun e => h (e ▸ hc)
    obtain ⟨G', k, hk, hs, hfr, hwx⟩ := ih (hm.binary hG) (hF.congr frozen) hwF hc'
      (by rw [hzr]; simp_all)
    exact ⟨G', k + 1, by simpa using hk, .step hm hs,
      fun a ha c => (hfr a ha c).trans (frozen a ha c), hwx⟩

private theorem Binary.eq_of_adj {ℓ : X → V} {G : SimpleGraph V} (hG : Binary ℓ G) {x : X}
    {a b : V} (ha : G.Adj (ℓ x) a) (hb : G.Adj (ℓ x) b) : a = b := by
  by_contra h
  exact hG.not_leaf ha hb h ⟨x, rfl⟩

-- A vertex of degree three has no two neighbors besides two given ones.
private theorem Binary.eq_of_adj' [Finite V] {ℓ : X → V} {G : SimpleGraph V} (hG : Binary ℓ G)
    {v a b c d : V}
    (hv : v ∉ Set.range ℓ) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hc : G.Adj v c)
    (hd : G.Adj v d) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  classical
  by_contra hcd
  have h₁ : ({a, b, c, d} : Finset V) ⊆ (Set.toFinite (G.neighborSet v)).toFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [Set.Finite.mem_toFinset]
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have h₂ := Finset.card_le_card h₁
  rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hG.three v hv,
    Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm]),
    Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
    Finset.card_insert_of_notMem (by simpa using hcd), Finset.card_singleton] at h₂
  omega

private theorem exists_support {G : SimpleGraph V} {u v : V} (q : G.Walk u v) (h : u ≠ v) :
    ∃ l, q.support = u :: (l ++ [v]) := by
  cases q with
  | nil => exact absurd rfl h
  | cons _ q =>
    refine ⟨q.support.dropLast, ?_⟩
    conv_lhs => rw [Walk.support_cons, ← List.dropLast_append_getLast q.support_ne_nil,
      q.getLast_support]

-- A walk that starts in the finished part and avoids its end stays in the finished part.
private theorem Grown.stay {G : SimpleGraph V} {F : Set V} {p : V} (hF : Grown G F p) :
    ∀ (l : List V) (a : V), a ∈ F → (a :: l).IsChain G.Adj → p ∉ l → ∀ b ∈ l, b ∈ F
  | [], _, _, _, _ => by simp
  | c :: l, a, ha, hc, hp => by
    rw [List.isChain_cons_cons] at hc
    rw [List.mem_cons, not_or] at hp
    have hcF : c ∈ F := (Set.mem_insert_iff.1 (hF.closed a ha c hc.1)).resolve_left (Ne.symm hp.1)
    exact List.forall_mem_cons.2 ⟨hcF, hF.stay l c hcF hc.2 hp.2⟩

/-- A vertex `y` outside the finished part is reached from its end `p` by a path whose second
vertex `w` lies outside the finished part. -/
private theorem Grown.exists_path [Finite V] {G : SimpleGraph V} {F : Set V} {p y : V}
    (hF : Grown G F p) (hG : G.Connected) (hy : y ∉ insert p F) :
    ∃ w, G.Adj p w ∧ w ∉ insert p F ∧ (w = y ∨ ∃ l : List V, l.length ≤ Nat.card V ∧
      (p :: w :: (l ++ [y])).IsChain G.Adj ∧ (p :: w :: (l ++ [y])).Nodup) := by
  obtain ⟨q, hq⟩ := hG.exists_isPath p y
  have hlen := hq.length_lt_natCard
  rw [Set.mem_insert_iff, not_or] at hy
  obtain ⟨l, hl⟩ := exists_support q (Ne.symm hy.1)
  have hc := q.isChain_adj_support
  have hn := hq.support_nodup
  have hs := q.length_support
  rw [hl] at hc hn hs
  have hout : ∀ w r, l ++ [y] = w :: r → G.Adj p w ∧ w ∉ insert p F := by
    intro w r h
    rw [h, List.isChain_cons_cons] at hc
    rw [h, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hc.1, fun hw => ?_⟩
    have hwF := (Set.mem_insert_iff.1 hw).resolve_left (Ne.symm hn.1.1)
    have hyr : y ∈ w :: r := h ▸ by simp
    rcases List.mem_cons.1 hyr with rfl | hyr
    · exact hy.2 hwF
    · exact hy.2 (hF.stay r w hwF hc.2 hn.1.2 y hyr)
  cases l with
  | nil =>
    obtain ⟨h₁, h₂⟩ := hout y [] rfl
    exact ⟨y, h₁, h₂, Or.inl rfl⟩
  | cons w l =>
    obtain ⟨h₁, h₂⟩ := hout w (l ++ [y]) rfl
    refine ⟨w, h₁, h₂, Or.inr ⟨l, ?_, hc, hn⟩⟩
    simp only [List.length_cons, List.length_append, List.length_nil] at hs
    omega

/-- **Placing a leaf.** If more than the leaf of `x` lies outside the finished part `F` with end
`p`, then at most `|V|` nni operations, which keep every edge at `F` and `p`, make `F`, `p` and
the leaf of `x` a finished part whose end is a neighbor of `p` and of that leaf. -/
private theorem exists_place [Finite V] {ℓ : X → V} {G : SimpleGraph V} {F : Set V} {p y : V}
    {x : X} (hG : Binary ℓ G) (hF : Grown G F p) (hx : ℓ x ∉ insert p F) (hy : y ∉ insert p F)
    (hyx : y ≠ ℓ x) : ∃ G' k w, k ≤ Nat.card V ∧ Moves G k G' ∧
      (∀ a ∈ insert p F, ∀ b, G'.Adj a b ↔ G.Adj a b) ∧ G'.Adj p w ∧ G'.Adj w (ℓ x) ∧
      w ∉ insert (ℓ x) (insert p F) ∧ w ∉ Set.range ℓ ∧
      Grown G' (insert (ℓ x) (insert p F)) w := by
  have hp : p ∈ insert p F := Set.mem_insert _ _
  obtain ⟨w, hpw, hw, rfl | ⟨l, hl, hc, hn⟩⟩ := hF.exists_path hG.tree.connected hx
  · -- `p` cannot be a neighbor of the leaf of `x`: the leaf would be the way to `y`.
    exfalso
    obtain ⟨w, hpw', hw', rfl | ⟨l, -, hc, hn⟩⟩ := hF.exists_path hG.tree.connected hy
    · exact hyx (hF.single _ _ hpw' hpw (fun h => hw' (Set.mem_insert_of_mem _ h))
        fun h => hw (Set.mem_insert_of_mem _ h))
    · obtain rfl := hF.single _ _ hpw hpw' (fun h => hw (Set.mem_insert_of_mem _ h))
        fun h => hw' (Set.mem_insert_of_mem _ h)
      obtain ⟨z, r, hzr⟩ : ∃ z r, l ++ [y] = z :: r := by cases l <;> simp
      simp only [hzr, List.isChain_cons_cons, List.nodup_cons, List.mem_cons, not_or] at hc hn
      exact hn.1.2.1 (hG.eq_of_adj hpw.symm hc.2.1)
  have hwF : w ∉ F := fun h => hw (Set.mem_insert_of_mem _ h)
  obtain ⟨G', k, hk, hs, hfr, hwx⟩ := exists_pull l hG hF hwF hc hn
  have hG' := hs.binary hG
  have hpw' := (hfr p hp w).2 hpw
  have hwx' : w ≠ ℓ x := by rintro rfl; simp at hn
  have hpx : p ≠ ℓ x := fun h => hx (h ▸ hp)
  have hwl : w ∉ Set.range ℓ := hG'.not_leaf hpw'.symm hwx hpx
  have hw' : w ∉ insert (ℓ x) (insert p F) := by
    rw [Set.mem_insert_iff, not_or]
    exact ⟨hwx', hw⟩
  refine ⟨G', k, w, hk.trans hl, hs, hfr, hpw', hwx, hw', hwl, hw', ?_, ?_⟩
  · rintro a (rfl | rfl | ha) b hab
    · exact hG'.eq_of_adj hwx.symm hab ▸ Set.mem_insert _ _
    · by_cases hb : b ∈ F
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hb))
      · exact hF.single _ _ hpw ((hfr a hp b).1 hab) hwF hb ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (hF.closed a ha b ((hfr a (Set.mem_insert_of_mem _ ha) b).1 hab)))
  · intro b b' hb hb' hbF hbF'
    simp only [Set.mem_insert_iff, not_or] at hbF hbF'
    exact hG'.eq_of_adj' hwl hpw'.symm hwx hpx hb hb' hbF.2.1 hbF.1 hbF'.2.1 hbF'.1

/-! ### Caterpillars -/

/-- From `p` on, `G` contains the caterpillar whose spine vertices and their leaves are the pairs
of `L`, and whose last leaf is `z`. -/
private def Comb (G : SimpleGraph V) : V → List (V × V) → V → Prop
  | p, [], z => G.Adj p z
  | p, e :: L, z => G.Adj p e.1 ∧ G.Adj e.1 e.2 ∧ Comb G e.1 L z

/-- **Reaching a caterpillar.** If the leaves outside the finished part are those of `xs`, in this
order, and of `z`, nni operations that keep every edge at the finished part turn the rest of the
tree into the caterpillar with these leaves. -/
private theorem exists_comb [Finite V] {ℓ : X → V} (hℓ : Function.Injective ℓ) {z : X} :
    ∀ (xs : List X) {G : SimpleGraph V} {F : Set V} {p : V}, Binary ℓ G → Grown G F p →
      (xs ++ [z]).Nodup → (∀ x ∈ xs ++ [z], ℓ x ∉ insert p F) →
      (insert p F).ncard + 2 * xs.length + 1 = Nat.card V →
      ∃ G' k, ∃ us : List V, k ≤ xs.length * Nat.card V ∧ Moves G k G' ∧
        (∀ a ∈ insert p F, ∀ b, G'.Adj a b ↔ G.Adj a b) ∧ us.length = xs.length ∧
        Comb G' p (us.zip (xs.map ℓ)) (ℓ z) ∧
        ∀ v, v ∈ insert p F ∨ v ∈ us ++ (xs.map ℓ ++ [ℓ z]) := by
  intro xs
  induction xs with
  | nil =>
    intro G F p hG hF _ hz hcard
    have hz' := hz z (by simp)
    have huniv : insert (ℓ z) (insert p F) = Set.univ := by
      rw [Set.eq_univ_iff_ncard, Set.ncard_insert_of_notMem hz']
      simpa using hcard
    have hmem : ∀ v, v ∉ insert p F → v = ℓ z := fun v hv =>
      (Set.mem_insert_iff.1 (huniv ▸ Set.mem_univ v)).resolve_right hv
    obtain ⟨w, hpw, hw, -⟩ := hF.exists_path hG.tree.connected hz'
    refine ⟨G, 0, [], by simp, .refl _, fun _ _ _ => Iff.rfl, rfl, hmem w hw ▸ hpw, fun v => ?_⟩
    by_cases hv : v ∈ insert p F
    · exact Or.inl hv
    · exact Or.inr (by simp [hmem v hv])
  | cons x xs ih =>
    intro G F p hG hF hn hx hcard
    rw [List.cons_append, List.nodup_cons] at hn
    have hzx : ℓ z ≠ ℓ x := fun h => hn.1 (hℓ h ▸ by simp)
    obtain ⟨G₁, k₁, w, hk₁, hs₁, hfr₁, hpw, hwx, hw, hwl, hF₁⟩ :=
      exists_place hG hF (hx x (by simp)) (hx z (by simp)) hzx
    have hsub : insert p F ⊆ insert w (insert (ℓ x) (insert p F)) := fun a ha =>
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha)
    obtain ⟨G₂, k₂, us, hk₂, hs₂, hfr₂, hus, hcomb, hcov⟩ := ih (hs₁.binary hG) hF₁ hn.2
      (fun x' hx' => by
        simp only [Set.mem_insert_iff, not_or]
        have h := hx x' (List.mem_cons_of_mem _ hx')
        rw [Set.mem_insert_iff, not_or] at h
        exact ⟨fun e => hwl ⟨x', e⟩, fun e => hn.1 (hℓ e ▸ hx'), h⟩)
      (by
        rw [Set.ncard_insert_of_notMem hw, Set.ncard_insert_of_notMem (hx x (by simp))]
        rw [List.length_cons] at hcard
        omega)
    refine ⟨G₂, k₁ + k₂, w :: us, ?_, hs₁.trans hs₂, fun a ha b =>
      (hfr₂ a (hsub ha) b).trans (hfr₁ a ha b), by simp [hus], ?_, fun v => ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · exact ⟨(hfr₂ p (hsub (Set.mem_insert _ _)) w).2 hpw,
        (hfr₂ w (Set.mem_insert _ _) (ℓ x)).2 hwx, hcomb⟩
    · have h := hcov v
      simp only [Set.mem_insert_iff, List.map_cons, List.cons_append, List.mem_cons,
        List.mem_append] at h ⊢
      tauto

/-- An unrooted binary tree with `m` leaves has `2 m - 2` vertices. -/
private theorem Binary.card_add_two [Finite V] {ℓ : X → V} {G : SimpleGraph V} (hG : Binary ℓ G)
    (hℓ : Function.Injective ℓ) : Nat.card V + 2 = 2 * Nat.card X := by
  classical
  have := Fintype.ofFinite V
  have := Finite.of_injective ℓ hℓ
  have := Fintype.ofFinite X
  have hdeg : ∀ v, G.degree v = if v ∈ Finset.univ.image ℓ then 1 else 3 := by
    intro v
    rw [← ncard_neighborSet]
    split
    · next h =>
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
      exact hG.one x
    · next h => exact hG.three v fun ⟨x, hx⟩ => h (Finset.mem_image.2 ⟨x, by simp, hx⟩)
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hE := hG.tree.card_edgeFinset
  simp only [hdeg, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  have h₁ := Finset.card_image_of_injective Finset.univ hℓ
  have h₂ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun v => v ∈ Finset.univ.image ℓ)
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at h₂
  rw [Finset.card_univ] at h₁ h₂
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

private theorem Comb.inf {G H : SimpleGraph V} {z : V} :
    ∀ {L : List (V × V)} {p : V}, Comb G p L z → Comb H p L z → Comb (G ⊓ H) p L z
  | [], _, h, h' => ⟨h, h'⟩
  | _ :: _, _, h, h' => ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, h.2.2.inf h'.2.2⟩

private theorem Comb.comap {H : SimpleGraph W} (f : V → W) {z : V} :
    ∀ {L : List (V × V)} {p : V}, Comb H (f p) (L.map (Prod.map f f)) (f z) →
      Comb (H.comap f) p L z
  | [], _, h => h
  | _ :: _, _, h => ⟨h.1, h.2.1, h.2.2.comap f⟩

private theorem Comb.reachable {G : SimpleGraph V} {z : V} :
    ∀ {L : List (V × V)} {p : V}, Comb G p L z →
      ∀ v ∈ L.map Prod.fst ++ (L.map Prod.snd ++ [z]), G.Reachable p v
  | [], _, h => by simpa using SimpleGraph.Adj.reachable h
  | e :: L, p, h => by
    have h₁ : G.Reachable p e.1 := h.1.reachable
    have ih := h.2.2.reachable
    simp only [List.mem_append, List.map_cons, List.mem_cons] at ih ⊢
    rintro v ((rfl | hv) | (rfl | hv) | hv)
    · exact h₁
    · exact h₁.trans (ih v (Or.inl hv))
    · exact h₁.trans h.2.1.reachable
    · exact h₁.trans (ih v (Or.inr (Or.inl hv)))
    · exact h₁.trans (ih v (Or.inr (Or.inr hv)))

-- Two lists that cover types of their own lengths match by a bijection of these types.
private theorem exists_equiv_map [Finite V] [Finite W] {A : List V} {B : List W}
    (hA : ∀ v, v ∈ A) (hB : ∀ w, w ∈ B) (hV : A.length = Nat.card V) (hW : B.length = Nat.card W)
    (h : A.length = B.length) : ∃ f : V ≃ W, A.map f = B := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have nodup : ∀ {U : Type} [Fintype U] [DecidableEq U] (l : List U), (∀ u, u ∈ l) →
      l.length = Nat.card U → l.Nodup := by
    intro U _ _ l hl hlen
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.eq_univ_iff_forall.2 fun u => List.mem_toFinset.2 (hl u)] at hlen
    exact Multiset.toFinset_card_eq_card_iff_nodup.1 hlen.symm
  let a := (nodup A hA hV).getEquivOfForallMemList A hA
  let b := (nodup B hB hW).getEquivOfForallMemList B hB
  refine ⟨a.symm.trans ((finCongr h).trans b),
    List.ext_getElem (by simpa using h) fun i h₁ h₂ => ?_⟩
  rw [List.length_map] at h₁
  have h₃ : a.symm A[i] = ⟨i, h₁⟩ := a.symm_apply_eq.2 rfl
  rw [List.getElem_map]
  change b (finCongr h (a.symm A[i])) = _
  rw [h₃]
  rfl

/-- Two trees that are caterpillars with the same leaves in the same order are isomorphic. -/
private theorem exists_iso_of_comb [Finite V] [Finite W] {ℓ : X → V} {ℓ' : X → W}
    {G : SimpleGraph V} {H : SimpleGraph W} {r z : X} {xs : List X} {us : List V} {us' : List W}
    (hG : G.IsTree) (hH : H.IsTree) (hus : us.length = xs.length) (hus' : us'.length = xs.length)
    (hc : Comb G (ℓ r) (us.zip (xs.map ℓ)) (ℓ z)) (hc' : Comb H (ℓ' r) (us'.zip (xs.map ℓ')) (ℓ' z))
    (hcov : ∀ v, v ∈ ℓ r :: (us ++ (xs.map ℓ ++ [ℓ z])))
    (hcov' : ∀ w, w ∈ ℓ' r :: (us' ++ (xs.map ℓ' ++ [ℓ' z])))
    (hV : Nat.card V = 2 * xs.length + 2) (hW : Nat.card W = 2 * xs.length + 2)
    (hX : ∀ x, x ∈ r :: (xs ++ [z])) : ∃ e : G ≃g H, ∀ x, e (ℓ x) = ℓ' x := by
  have hlen : (ℓ r :: (us ++ (xs.map ℓ ++ [ℓ z]))).length = 2 * xs.length + 2 := by
    simp [hus]; omega
  have hlen' : (ℓ' r :: (us' ++ (xs.map ℓ' ++ [ℓ' z]))).length = 2 * xs.length + 2 := by
    simp [hus']; omega
  obtain ⟨f, hf⟩ := exists_equiv_map hcov hcov' (hlen.trans hV.symm) (hlen'.trans hW.symm)
    (hlen.trans hlen'.symm)
  simp only [List.map_cons, List.map_append, List.map_nil, List.cons.injEq] at hf
  obtain ⟨hr, hf⟩ := hf
  obtain ⟨hu, hf⟩ := List.append_inj hf (by simp [hus, hus'])
  obtain ⟨hxs, hz⟩ := List.append_inj hf (by simp)
  have hz : f (ℓ z) = ℓ' z := by simpa using hz
  have hℓ : ∀ x, f (ℓ x) = ℓ' x := by
    intro x
    rw [List.map_map, List.map_inj_left] at hxs
    rcases List.mem_cons.1 (hX x) with rfl | hx
    · exact hr
    · rcases List.mem_append.1 hx with hx | hx
      · exact hxs x hx
      · rw [List.mem_singleton.1 hx, hz]
  have hcomb : Comb (G ⊓ H.comap f) (ℓ r) (us.zip (xs.map ℓ)) (ℓ z) := by
    refine hc.inf (Comb.comap f ?_)
    rwa [← List.zip_map, hu, hxs, hr, hz]
  have hconn : (G ⊓ H.comap f).Connected := by
    have := hG.connected.nonempty
    have hreach : ∀ v, (G ⊓ H.comap f).Reachable (ℓ r) v := by
      intro v
      rcases List.mem_cons.1 (hcov v) with rfl | hv
      · rfl
      · refine hcomb.reachable v ?_
        rwa [List.map_fst_zip (by simp [hus]), List.map_snd_zip (by simp [hus])]
    exact ⟨fun v w => (hreach v).symm.trans (hreach w)⟩
  have h₁ := (isTree_iff_minimal_connected.1 hG).eq_of_le hconn inf_le_left
  have h₂ := (isTree_iff_minimal_connected.1 ((Iso.comap f H).isTree_iff.2 hH)).eq_of_le hconn
    inf_le_right
  obtain rfl : G = H.comap f := h₁.symm.trans h₂
  exact ⟨Iso.comap f H, hℓ⟩

/-- **The nni diameter is polynomial.** Any two unrooted binary trees with the same finite set of
taxa are joined by at most `n ^ 2` nni operations, `n` being their number of vertices, followed by
a label-preserving isomorphism. -/
private theorem exists_moves [Finite V] [Finite W] {ℓ : X → V} {ℓ' : X → W} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : Binary ℓ G) (hℓ : Function.Injective ℓ) (hH : Binary ℓ' H)
    (hℓ' : Function.Injective ℓ') : ∃ k ≤ Nat.card V * Nat.card V, ∃ G', Moves G k G' ∧
      ∃ e : G' ≃g H, ∀ x, e (ℓ x) = ℓ' x := by
  classical
  have := Finite.of_injective ℓ hℓ
  have := Fintype.ofFinite X
  have hV := hG.card_add_two hℓ
  have hW := hH.card_add_two hℓ'
  have hpos : 0 < Nat.card V := by
    have := hG.tree.connected.nonempty
    exact Nat.card_pos
  obtain ⟨l, hl, hln⟩ : ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = Nat.card X :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp, by simp⟩
  obtain ⟨hlX, hlc⟩ := hln
  obtain ⟨r, l, rfl⟩ : ∃ r l', l = r :: l' := List.exists_cons_of_ne_nil (by
    rintro rfl
    rw [List.length_nil] at hlc
    omega)
  obtain ⟨xs, z, rfl⟩ : ∃ xs z, l = xs ++ [z] := by
    rcases List.eq_nil_or_concat l with rfl | ⟨xs, z, h⟩
    · rw [List.length_singleton] at hlc
      omega
    · exact ⟨xs, z, by simpa using h⟩
  have hc : Nat.card X = xs.length + 2 := by rw [← hlc]; simp
  have hstart : ∀ {U : Type} [Finite U] {m : X → U} {K : SimpleGraph U}, Binary m K →
      Function.Injective m → Nat.card U + 2 = 2 * Nat.card X →
      ∃ K' k, ∃ us : List U, k ≤ xs.length * Nat.card U ∧ Moves K k K' ∧ us.length = xs.length ∧
        Comb K' (m r) (us.zip (xs.map m)) (m z) ∧ ∀ v, v ∈ m r :: (us ++ (xs.map m ++ [m z])) := by
    intro U _ m K hK hm hU
    have hgrown : Grown K ∅ (m r) := ⟨by simp, by simp, fun b b' hb hb' _ _ => hK.eq_of_adj hb hb'⟩
    obtain ⟨K', k, us, hk, hs, -, hus, hcomb, hcov⟩ := exists_comb hm xs (z := z) hK hgrown
      (List.nodup_cons.1 hl).2
      (fun x hx => by
        rw [insert_empty_eq, Set.mem_singleton_iff]
        exact fun e => (List.nodup_cons.1 hl).1 (hm e ▸ hx))
      (by simp; omega)
    exact ⟨K', k, us, hk, hs, hus, hcomb, fun v => by simpa using hcov v⟩
  obtain ⟨G₁, k₁, us, hk₁, hs₁, hus, hcomb, hcov⟩ := hstart hG hℓ hV
  obtain ⟨H₁, k₂, us', hk₂, hs₂, hus', hcomb', hcov'⟩ := hstart hH hℓ' hW
  obtain ⟨e, he⟩ := exists_iso_of_comb (hs₁.binary hG).tree (hs₂.binary hH).tree hus hus' hcomb
    hcomb' hcov hcov' (by omega) (by omega) hlX
  obtain ⟨G', hs, e', he'⟩ := (hs₂.symm hH).transport e he
  refine ⟨k₁ + k₂, ?_, G', hs₁.trans hs, e', he'⟩
  have h : Nat.card W = Nat.card V := by omega
  rw [h] at hk₂
  calc k₁ + k₂ ≤ (xs.length + xs.length) * Nat.card V := by rw [Nat.add_mul]; omega
    _ ≤ Nat.card V * Nat.card V := Nat.mul_le_mul_right _ (by omega)

/-! ### The nni distance on a fixed vertex set -/

/-- The leaf of the taxon `x`, as a vertex. -/
private def leafAt (T : UnrootedBinaryTree X) (x : X) : T.V := T.label x

private theorem leafAt_injective (T : UnrootedBinaryTree X) : Function.Injective (leafAt T) :=
  fun _ _ h => T.label.injective (Subtype.ext h)

private theorem mem_range_leafAt {T : UnrootedBinaryTree X} {v : T.V} :
    v ∈ Set.range (leafAt T) ↔ T.G.degree v = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (T.label x).2
  · intro h
    exact ⟨T.label.symm ⟨v, h⟩, congrArg Subtype.val (T.label.apply_symm_apply ⟨v, h⟩)⟩

private theorem binary_leafAt (T : UnrootedBinaryTree X) : Binary (leafAt T) T.G where
  tree := T.isTree
  one x := by rw [ncard_neighborSet]; exact (T.label x).2
  three v hv := by
    rw [ncard_neighborSet]
    exact T.degree_eq_three v fun h => hv (mem_range_leafAt.2 h)

/-- The unrooted binary tree of a graph with the same vertices and leaves as `T`. -/
private noncomputable def treeOf (T : UnrootedBinaryTree X) {G : SimpleGraph T.V}
    (hG : Binary (leafAt T) G) : UnrootedBinaryTree X := by
  classical
  exact
  { V := T.V
    G := G
    isTree := hG.tree
    label := Equiv.ofBijective (fun x => ⟨leafAt T x, by rw [← ncard_neighborSet, hG.one x]⟩)
      ⟨fun x y h => leafAt_injective T (by simpa only [Subtype.mk.injEq] using h), fun v => by
        by_contra hv
        have h := hG.three v.1 fun ⟨x, hx⟩ => hv ⟨x, Subtype.ext hx⟩
        rw [ncard_neighborSet, v.2] at h
        omega⟩
    degree_eq_three := fun v hv => by
      rw [← ncard_neighborSet]
      exact hG.three v fun ⟨x, hx⟩ => hv (by rw [← ncard_neighborSet, ← hx, hG.one x]) }

/-- One nni operation in front of a sequence of nni operations. -/
private theorem atMost_cons {T T' T₂ : UnrootedBinaryTree X} {k : ℕ} (h : IsNNIStep T T')
    (h' : NNIDistanceAtMost T' T₂ k) : NNIDistanceAtMost T T₂ (k + 1) := by
  obtain ⟨j, S, hj, h₀, hS, hl⟩ := h'
  refine ⟨j + 1, Fin.cons T S, by omega, ⟨Iso.refl, fun _ => rfl⟩, fun i => ?_, hl⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · obtain ⟨u, v, b, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇, e, he⟩ := h
    obtain ⟨e', he'⟩ := h₀
    exact ⟨u, v, b, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇, e.trans e', fun x =>
      (congrArg e' (he x)).trans (he' x)⟩
  · exact hS i

/-- Nni operations on the vertex set of `T` give a sequence of trees. -/
private theorem atMost_of_moves {T₂ : UnrootedBinaryTree X} {k : ℕ} :
    ∀ {T : UnrootedBinaryTree X} {H : SimpleGraph T.V}, Moves T.G k H →
      (∃ e : H ≃g T₂.G, ∀ x, e (leafAt T x) = leafAt T₂ x) → NNIDistanceAtMost T T₂ k := by
  induction k with
  | zero =>
    intro T H h he
    cases h
    exact ⟨0, fun _ => T₂, le_rfl, he, fun i => i.elim0, Iso.refl, fun _ => rfl⟩
  | succ k ih =>
    intro T H h he
    cases h with
    | @step _ _ _ u v b c hm hs =>
      have hB := hm.binary (binary_leafAt T)
      exact atMost_cons (T' := treeOf T hB)
        ⟨u, v, b, c, hm.uv,
          fun h => (binary_leafAt T).not_leaf hm.uv hm.ub hm.bv.symm (mem_range_leafAt.2 h),
          fun h => (binary_leafAt T).not_leaf hm.uv.symm hm.vc hm.cu.symm (mem_range_leafAt.2 h),
          hm.ub, hm.bv, hm.vc, hm.cu, Iso.refl, fun _ => rfl⟩
        (ih (T := treeOf T hB) hs he)

/-- A sequence of trees gives nni operations on the vertex set of the first tree. -/
private theorem exists_moves_of_steps {k : ℕ} :
    ∀ (S : Fin (k + 1) → UnrootedBinaryTree X), (∀ j : Fin k, IsNNIStep (S j.castSucc) (S j.succ)) →
      ∃ H, Moves (S 0).G k H ∧
        ∃ e : H ≃g (S (Fin.last k)).G, ∀ x, e (leafAt (S 0) x) = leafAt (S (Fin.last k)) x := by
  induction k with
  | zero => exact fun S _ => ⟨_, .refl _, Iso.refl, fun _ => rfl⟩
  | succ k ih =>
    intro S hS
    obtain ⟨u, v, b, c, h₁, -, -, h₄, h₅, h₆, h₇, e, he⟩ := hS 0
    obtain ⟨H, hH, e', he'⟩ := ih (fun j => S j.succ) fun j => hS j.succ
    obtain ⟨H', hH', e'', he''⟩ := hH.transport (ℓ := leafAt (S 0)) e he
    exact ⟨H', .step ⟨h₁, h₄, h₆, h₅, h₇⟩ hH', e''.trans e', fun x =>
      (congrArg e' (he'' x)).trans (he' x)⟩

/-- **The nni distance on a fixed vertex set.** If the nni distance from `T₁` to `T₂` is at most
`K`, then at most `K` nni operations on the vertex set of `T₁` lead to a graph isomorphic to `T₂`,
and their number is also at most `n ^ 2` for the number `n` of vertices. -/
private theorem exists_moves_of_atMost {T₁ T₂ : UnrootedBinaryTree X} {K : ℕ}
    (h : NNIDistanceAtMost T₁ T₂ K) : ∃ k ≤ K, k ≤ Nat.card T₁.V * Nat.card T₁.V ∧
      ∃ H, Moves T₁.G k H ∧
        ∃ e : H ≃g T₂.G, ∀ x, e (leafAt T₁ x) = leafAt T₂ x := by
  obtain ⟨k, S, hk, ⟨e₁, he₁⟩, hS, ⟨e₂, he₂⟩⟩ := h
  obtain ⟨k', hk', H', hH', e', he'⟩ := exists_moves (binary_leafAt T₁) (leafAt_injective T₁)
    (binary_leafAt T₂) (leafAt_injective T₂)
  by_cases h : k ≤ Nat.card T₁.V * Nat.card T₁.V
  · obtain ⟨H, hH, e, he⟩ := exists_moves_of_steps S hS
    obtain ⟨H', hH', e', he'⟩ := hH.transport (ℓ := leafAt T₁) e₁ he₁
    exact ⟨k, hk, h, H', hH', (e'.trans e).trans e₂, fun x =>
      (congrArg e₂ ((congrArg e (he' x)).trans (he x))).trans (he₂ x)⟩
  · exact ⟨k', by omega, hk', H', hH', e', he'⟩

/-! ### Playing nni operations on edge lists -/

private abbrev Edges := List (ℕ × ℕ)

/-- The nni operation `nniSwap · u v b c`, written `((u, b), (v, c))`: the two edges it removes. -/
private abbrev Op := (ℕ × ℕ) × (ℕ × ℕ)

/-- `e` and `f` are the same undirected edge. -/
private def same (e f : ℕ × ℕ) : Bool :=
  (decide (e.1 = f.1) && decide (e.2 = f.2)) || (decide (e.1 = f.2) && decide (e.2 = f.1))

/-- The undirected edge `f` is listed in `E`. -/
private def has (E : Edges) (f : ℕ × ℕ) : Bool := E.any (same f)

/-- The image of the edge `e` under the operation `o`. -/
private def moveEdge (o : Op) (e : ℕ × ℕ) : ℕ × ℕ :=
  if same o.1 e then (o.1.1, o.2.2) else if same o.2 e then (o.2.1, o.1.2) else e

/-- The operation `o` is allowed in the graph of `E`: `uv`, `ub` and `vc` are edges, `b ≠ v` and
`c ≠ u`. -/
private def allowed (E : Edges) (o : Op) : Bool :=
  has E (o.1.1, o.2.1) && has E o.1 && has E o.2 && !decide (o.1.2 = o.2.1) &&
    !decide (o.2.2 = o.1.1)

/-- One operation on an edge list, with the record whether all operations so far were allowed. -/
private def step (s : Edges × Bool) (o : Op) : Edges × Bool :=
  (s.1.map (moveEdge o), s.2 && allowed s.1 o)

/-- The operations `M`, played on the edge list `E`. -/
private def run (E : Edges) (M : List Op) : Edges × Bool := M.foldl step (E, true)

private theorem same_iff {e f : ℕ × ℕ} : same e f = true ↔ s(e.1, e.2) = s(f.1, f.2) := by
  simp only [same, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Sym2.eq_iff]

private theorem has_iff {E : Edges} {f : ℕ × ℕ} :
    has E f = true ↔ ∃ e ∈ E, s(f.1, f.2) = s(e.1, e.2) := by
  simp only [has, List.any_eq_true, same_iff]

private theorem graph_adj {n : ℕ} {E : Edges} {u v : Fin n} :
    (edgeGraph n E).Adj u v ↔ u ≠ v ∧ has E (u, v) = true := by
  rw [has_iff]
  change u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) ↔ _
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (h | h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, Sym2.eq_swap⟩
  · rintro ⟨⟨a, b⟩, h, e⟩
    rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> dsimp only at h₁ h₂ <;> subst h₁ h₂
    · exact Or.inl h
    · exact Or.inr h

private theorem allowed_iff {E : Edges} {u v b c : ℕ} : allowed E ((u, b), (v, c)) = true ↔
    has E (u, v) = true ∧ has E (u, b) = true ∧ has E (v, c) = true ∧ b ≠ v ∧ c ≠ u := by
  simp [allowed, and_assoc]

private theorem run_cons (E : Edges) (o : Op) (M : List Op) :
    run E (o :: M) = ((run (step (E, true) o).1 M).1,
      (step (E, true) o).2 && (run (step (E, true) o).1 M).2) := by
  have key : ∀ (M : List Op) (E : Edges) (b : Bool),
      M.foldl step (E, b) = ((M.foldl step (E, true)).1, b && (M.foldl step (E, true)).2) := by
    intro M
    induction M with
    | nil => intro E b; simp
    | cons o M ih =>
      intro E b
      simp only [List.foldl_cons]
      rw [ih _ (step (E, b) o).2, ih _ (step (E, true) o).2]
      simp [step, Bool.and_assoc]
  exact key M _ _

/-- The pairs in `E` join distinct vertices below `n`. -/
private def Proper (n : ℕ) (E : Edges) : Prop := ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private theorem Proper.step {n : ℕ} {E : Edges} (hE : Proper n E) {o : Op}
    (h₁ : o.1.1 < n ∧ o.1.2 < n) (h₂ : o.2.1 < n ∧ o.2.2 < n) (hbv : o.1.2 ≠ o.2.1)
    (hcu : o.2.2 ≠ o.1.1) (b : Bool) : Proper n (step (E, b) o).1 := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
  unfold moveEdge
  split
  · exact ⟨h₁.1, h₂.2, hcu.symm⟩
  · split
    · exact ⟨h₂.1, h₁.2, hbv.symm⟩
    · exact hE f hf

private theorem Proper.of_has {n : ℕ} {E : Edges} (hE : Proper n E) {f : ℕ × ℕ}
    (h : has E f = true) : f.1 < n ∧ f.2 < n ∧ f.1 ≠ f.2 := by
  obtain ⟨e, he, h⟩ := has_iff.1 h
  have := hE e he
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

/-- Playing one operation on an edge list is the nni operation on its graph. -/
private theorem graph_step {n : ℕ} {E : Edges} {u v b c : Fin n} (huv : u ≠ v) (hbv : b ≠ v)
    (h₁ : has E (u, b) = true) (h₂ : has E (v, c) = true) (r : Bool) :
    edgeGraph n (step (E, r) ((u, b), (v, c))).1 =
      nniSwap (edgeGraph n E) u v b c := by
  have cast : ∀ x y a b : Fin n, s((x : ℕ), (y : ℕ)) = s((a : ℕ), (b : ℕ)) ↔ s(x, y) = s(a, b) := by
    intro x y a b
    simp only [Sym2.eq_iff, Fin.ext_iff]
  ext x y
  rw [graph_adj, swap_adj, graph_adj, has_iff, has_iff]
  simp only [step, List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨hxy, e, he, h⟩
    unfold moveEdge at h
    split at h
    · exact Or.inr ⟨Or.inl ((cast _ _ _ _).1 h), hxy⟩
    · split at h
      · exact Or.inr ⟨Or.inr ((cast _ _ _ _).1 h), hxy⟩
      · next h₃ h₄ =>
        rw [same_iff] at h₃ h₄
        exact Or.inl ⟨⟨hxy, e, he, h⟩, fun h' => h₃ (((cast _ _ _ _).2 h').symm.trans h),
          fun h' => h₄ (((cast _ _ _ _).2 h').symm.trans h)⟩
  · rintro (⟨⟨hxy, e, he, h⟩, h₃, h₄⟩ | ⟨h | h, hxy⟩)
    · refine ⟨hxy, e, he, ?_⟩
      rw [moveEdge, ite_eq_right fun h' => h₃ ((cast _ _ _ _).1 (h.trans (same_iff.1 h').symm)),
        ite_eq_right fun h' => h₄ ((cast _ _ _ _).1 (h.trans (same_iff.1 h').symm))]
      exact h
    · obtain ⟨e, he, h'⟩ := has_iff.1 h₁
      refine ⟨hxy, e, he, ?_⟩
      rw [moveEdge, ite_eq_left (same_iff.2 h')]
      exact (cast _ _ _ _).2 h
    · obtain ⟨e, he, h'⟩ := has_iff.1 h₂
      refine ⟨hxy, e, he, ?_⟩
      rw [moveEdge, ite_eq_right, ite_eq_left (same_iff.2 h')]
      · exact (cast _ _ _ _).2 h
      · intro h''
        rcases Sym2.eq_iff.1 ((cast _ _ _ _).1 ((same_iff.1 h'').trans h'.symm)) with h | h
        · exact huv h.1
        · exact hbv h.2

/-- **Soundness of played operations.** -/
private theorem moves_of_run {n : ℕ} :
    ∀ (M : List Op) {E : Edges}, Proper n E → (run E M).2 = true →
      Moves (edgeGraph n E) M.length (edgeGraph n (run E M).1)
  | [], _, _, _ => .refl _
  | ((u, b), (v, c)) :: M, E, hE, h => by
    rw [run_cons] at h ⊢
    obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨huv, hub, hvc, hbv, hcu⟩ := allowed_iff.1 h₁
    obtain ⟨hun, hbn, hub'⟩ := hE.of_has hub
    obtain ⟨hvn, hcn, hvc'⟩ := hE.of_has hvc
    have huv' := (hE.of_has huv).2.2
    have ih := moves_of_run M (hE.step ⟨hun, hbn⟩ ⟨hvn, hcn⟩ hbv hcu true) h
    dsimp only at hun hbn hub' hvn hcn hvc' huv'
    rw [graph_step (u := ⟨u, hun⟩) (v := ⟨v, hvn⟩) (b := ⟨b, hbn⟩) (c := ⟨c, hcn⟩)
      (by simpa using huv') (by simpa using hbv) hub hvc] at ih
    exact .step ⟨graph_adj.2 ⟨by simpa using huv', huv⟩, graph_adj.2 ⟨by simpa using hub', hub⟩,
      graph_adj.2 ⟨by simpa using hvc', hvc⟩, by simpa using hbv, by simpa using hcu⟩ ih

/-- **Completeness of played operations.** -/
private theorem exists_run {n : ℕ} {G H : SimpleGraph (Fin n)} {k : ℕ} (h : Moves G k H) :
    ∀ {E : Edges}, Proper n E → edgeGraph n E = G → ∃ M : List Op, M.length = k ∧
      (∀ o ∈ M, (o.1.1 < n ∧ o.1.2 < n) ∧ o.2.1 < n ∧ o.2.2 < n) ∧
      (run E M).2 = true ∧ edgeGraph n (run E M).1 = H := by
  induction h with
  | refl G => exact fun _ hE => ⟨[], rfl, by simp, rfl, hE⟩
  | @step G H k u v b c hm _ ih =>
    intro E hE hG
    have huv := (graph_adj.1 (hG ▸ hm.uv)).2
    have hub := (graph_adj.1 (hG ▸ hm.ub)).2
    have hvc := (graph_adj.1 (hG ▸ hm.vc)).2
    have hbv : (b : ℕ) ≠ v := fun h => hm.bv (Fin.ext h)
    have hcu : (c : ℕ) ≠ u := fun h => hm.cu (Fin.ext h)
    obtain ⟨M, hk, hlt, hrun, hH⟩ := ih (E := (step (E, true) ((u, b), (v, c))).1)
      (hE.step ⟨u.2, b.2⟩ ⟨v.2, c.2⟩ hbv hcu true)
      (by rw [graph_step hm.uv.ne hm.bv hub hvc, hG])
    refine ⟨((u, b), (v, c)) :: M, by rw [List.length_cons, hk],
      List.forall_mem_cons.2 ⟨⟨⟨u.2, b.2⟩, v.2, c.2⟩, hlt⟩, ?_, ?_⟩ <;> rw [run_cons]
    · exact Bool.and_eq_true_iff.2 ⟨allowed_iff.2 ⟨huv, hub, hvc, hbv, hcu⟩, hrun⟩
    · exact hH

/-! ### Checking the two trees -/

/-- The number of listed edges at `v`. -/
private def deg (E : Edges) (v : ℕ) : ℕ := E.countP fun e => decide (e.1 = v) || decide (e.2 = v)

/-- `x` is listed in `L`. -/
private def lists (L : List ℕ) (x : ℕ) : Bool := L.any fun y => decide (y = x)

/-- The check that `t` is an unrooted binary phylogenetic tree on `m` taxa. The table `D` holds
pairs `(v, d)` of a vertex and a number such that every vertex occurs and every `v ≠ 0` has a
neighbor with a smaller number; this makes the graph connected. -/
private def treeOk (m : ℕ) (t : TreeData) (D : List (ℕ × ℕ)) : Bool :=
  decide (t.2.1.length + 1 = t.1) &&
  (t.2.1.all fun e => decide (e.1 < t.1) && decide (e.2 < t.1) && !decide (e.1 = e.2) &&
    decide (t.2.1.countP (same e) = 1)) &&
  decide (t.2.2.length = m) &&
  (t.2.2.all fun v => decide (v < t.1) && decide (t.2.2.countP (fun w => decide (w = v)) = 1)) &&
  ((List.range (t.2.1.length + 1)).all fun v =>
    decide (deg t.2.1 v = if lists t.2.2 v then 1 else 3) && D.any fun d => decide (d.1 = v)) &&
  D.all fun d => decide (d.1 = 0) || D.any fun d' => decide (d'.2 < d.2) && has t.2.1 (d.1, d'.1)

private theorem lists_iff {L : List ℕ} {x : ℕ} : lists L x = true ↔ x ∈ L := by
  simp only [lists, List.any_eq_true, decide_eq_true_eq, exists_eq_right]

-- An edge list is simple exactly when it lists each of its undirected edges once.
private theorem simple_iff {n : ℕ} {E : Edges} :
    (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ↔
      ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ E.countP (same e) = 1 := by
  constructor
  · rintro ⟨hn, h⟩ e he
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h e he
    refine ⟨h₁, h₂, h₃, ?_⟩
    rw [← List.nodup_iff_count_eq_one.1 hn e he, List.count_eq_countP]
    refine List.countP_congr fun f hf => ?_
    rw [same_iff, beq_iff_eq, Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · exact Prod.ext h.1.symm h.2.symm
      · exact absurd (show (e.2, e.1) ∈ E by rw [h.1, h.2]; exact hf) h₄
    · rintro rfl
      exact Or.inl ⟨rfl, rfl⟩
  · intro h
    refine ⟨List.nodup_iff_count_eq_one.2 fun e he => le_antisymm ?_ (List.count_pos_iff.2 he),
      fun e he => ⟨(h e he).1, (h e he).2.1, (h e he).2.2.1, fun hr => (h e he).2.2.1 ?_⟩⟩
    · rw [← (h e he).2.2.2, List.count_eq_countP]
      exact List.countP_mono_left fun f _ hf => by rw [beq_iff_eq.1 hf, same_iff]
    · have hc := (h e he).2.2.2
      rw [List.countP_eq_length_filter, List.length_eq_one_iff] at hc
      obtain ⟨f, hf⟩ := hc
      have h₁ : e ∈ [f] := hf ▸ List.mem_filter.2 ⟨he, same_iff.2 rfl⟩
      have h₂ : (e.2, e.1) ∈ [f] := hf ▸ List.mem_filter.2 ⟨hr, same_iff.2 Sym2.eq_swap⟩
      exact congrArg Prod.fst ((List.mem_singleton.1 h₁).trans (List.mem_singleton.1 h₂).symm)

/-- In the graph of a simple edge list the degree of `v` is the number of listed edges at `v`. -/
private theorem ncard_neighborSet_eq {n : ℕ} (v : Fin n) :
    ∀ {E : Edges}, E.Nodup → (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) →
      ((edgeGraph n E).neighborSet v).ncard = deg E v
  | [], _, _ => by
    have : (edgeGraph n []).neighborSet v = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => by simpa [has] using (graph_adj.1 hw).2
    rw [this, Set.ncard_empty]
    rfl
  | (a, b) :: E, hn, h => by
    rw [List.nodup_cons] at hn
    have ih := ncard_neighborSet_eq v hn.2 fun e he =>
      ⟨(h e (.tail _ he)).1, (h e (.tail _ he)).2.1, (h e (.tail _ he)).2.2.1,
        fun hr => (h e (.tail _ he)).2.2.2 (.tail _ hr)⟩
    obtain ⟨ha, hb, hab, hr⟩ := h (a, b) (.head _)
    dsimp only at ha hb hab hr
    have hadj : ∀ w, (edgeGraph n ((a, b) :: E)).Adj v w ↔
        (edgeGraph n E).Adj v w ∨ s((v : ℕ), (w : ℕ)) = s(a, b) := by
      intro w
      rw [graph_adj, graph_adj, has_iff, has_iff, List.exists_mem_cons_iff]
      constructor
      · rintro ⟨h₁, h₂ | h₂⟩
        exacts [Or.inr h₂, Or.inl ⟨h₁, h₂⟩]
      · rintro (h₂ | h₂)
        · exact ⟨h₂.1, Or.inr h₂.2⟩
        · refine ⟨fun hvw => hab ?_, Or.inl h₂⟩
          rcases Sym2.eq_iff.1 h₂ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rw [← h₃, ← h₄, hvw]
    have hnew : ∀ w : Fin n, s((v : ℕ), (w : ℕ)) = s(a, b) →
        w ∉ (edgeGraph n E).neighborSet v := by
      intro w hw hE
      obtain ⟨e, he, h'⟩ := has_iff.1 (graph_adj.1 hE).2
      rcases Sym2.eq_iff.1 (hw.symm.trans h') with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hn.1 (by rw [show (a, b) = e from Prod.ext h₁ h₂]; exact he)
      · exact hr (.tail _ (by rw [show (b, a) = e from Prod.ext h₂ h₁]; exact he))
    have hinc : (decide (a = (v : ℕ)) || decide (b = (v : ℕ))) = true ↔
        (v : ℕ) = a ∨ (v : ℕ) = b := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, eq_comm, eq_comm (a := b)]
    rw [deg, List.countP_cons, ← deg, ← ih]
    by_cases hv : (v : ℕ) = a ∨ (v : ℕ) = b
    · obtain ⟨w, hw⟩ : ∃ w : Fin n, s((v : ℕ), (w : ℕ)) = s(a, b) := by
        rcases hv with rfl | rfl
        exacts [⟨⟨b, hb⟩, rfl⟩, ⟨⟨a, ha⟩, Sym2.eq_swap⟩]
      have hset : (edgeGraph n ((a, b) :: E)).neighborSet v =
          insert w ((edgeGraph n E).neighborSet v) := by
        ext y
        rw [mem_neighborSet, hadj, Set.mem_insert_iff, mem_neighborSet, or_comm, ← hw]
        refine or_congr_left ⟨fun h => ?_, fun h => by rw [h]⟩
        exact Fin.ext (Sym2.congr_right.1 h)
      rw [hset, Set.ncard_insert_of_notMem (hnew w hw), ite_eq_left (hinc.2 hv)]
    · rw [ite_eq_right (mt hinc.1 hv), Nat.add_zero]
      congr 1
      ext y
      rw [mem_neighborSet, hadj, mem_neighborSet, or_iff_left]
      intro h
      rcases Sym2.eq_iff.1 h with h | h
      exacts [hv (Or.inl h.1), hv (Or.inr h.1)]

private theorem length_add_one {m : ℕ} {t : TreeData} (h : IsPhyloTree m t) :
    t.2.1.length + 1 = t.1 := by
  have := (isTree_iff_connected_and_card.1 h.isTree).2
  rwa [TreeMinorContainment.card_edgeSet_edgeGraph h.simple.1 h.simple.2, Nat.card_fin] at this

private theorem proper {m : ℕ} {t : TreeData} (h : IsPhyloTree m t) : Proper t.1 t.2.1 :=
  fun e he => ⟨(h.simple.2 e he).1, (h.simple.2 e he).2.1, (h.simple.2 e he).2.2.1⟩

/-- **Soundness of the tree check.** -/
private theorem isPhyloTree_of_treeOk {m : ℕ} {t : TreeData} {D : List (ℕ × ℕ)}
    (h : treeOk m t D = true) : IsPhyloTree m t := by
  obtain ⟨n, E, L⟩ := t
  simp only [treeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true, Bool.or_eq_true, lists_iff, List.mem_range,
    and_assoc] at h
  obtain ⟨hcard, hE, hm, hL, hv, hD⟩ := h
  have hs := simple_iff.2 hE
  have hn : 0 < n := by omega
  have hdeg : ∀ v : Fin n, (TBRDistance.graph (n, E, L)).degree v = if (v : ℕ) ∈ L then 1 else 3 :=
    fun v => by
      rw [← ncard_neighborSet, ← (hv v (by omega)).1]
      exact ncard_neighborSet_eq v hs.1 hs.2
  have hreach : ∀ k, ∀ d ∈ D, d.2 < k → ∀ h : d.1 < n,
      (TBRDistance.graph (n, E, L)).Reachable ⟨d.1, h⟩ ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro d hd hk h
      rcases hD d hd with h₀ | ⟨d', hd', hlt, hhas⟩
      · simp only [h₀, Reachable.refl]
      · have hP : Proper n E := fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1⟩
        obtain ⟨-, h', hne⟩ := hP.of_has hhas
        have hadj : (TBRDistance.graph (n, E, L)).Adj ⟨d.1, h⟩ ⟨d'.1, h'⟩ :=
          graph_adj.2 ⟨by simpa using hne, hhas⟩
        exact hadj.reachable.trans (ih d' hd' (by omega) h')
  have hconn : (TBRDistance.graph (n, E, L)).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h₀ : ∀ v : Fin n, (TBRDistance.graph (n, E, L)).Reachable v ⟨0, hn⟩ := by
      intro v
      obtain ⟨d, hd, hdv⟩ := (hv v (by omega)).2
      have := hreach _ d hd (Nat.lt_succ_self _) (hdv ▸ v.2)
      simpa only [hdv] using this
    exact ⟨fun v w => (h₀ v).trans (h₀ w).symm⟩
  exact
  { simple := hs
    isTree := isTree_iff_connected_and_card.2 ⟨hconn, by
      rw [TreeMinorContainment.card_edgeSet_edgeGraph hs.1 hs.2, Nat.card_fin]
      exact hcard⟩
    length := hm
    lt := fun v hv => (hL v hv).1
    nodup := List.nodup_iff_count_eq_one.2 fun v hv => by
      rw [← (hL v hv).2, List.count_eq_countP]
      rfl
    leaf := fun v => by
      rw [hdeg]
      split <;> simp_all
    three := fun v => by
      rw [hdeg]
      split <;> simp }

/-- **Completeness of the tree check**, with a table of distances from the vertex `0`. -/
private theorem exists_treeOk {m : ℕ} {t : TreeData} (h : IsPhyloTree m t) :
    ∃ D : List (ℕ × ℕ), D.length = t.1 ∧ (∀ d ∈ D, d.1 < t.1 ∧ d.2 < t.1) ∧
      treeOk m t D = true := by
  have hcard := length_add_one h
  obtain ⟨n, E, L⟩ := t
  obtain ⟨hs, htree, hm, hlt, hnd, hleaf, hthree⟩ := h
  dsimp only at hcard hs hm hlt hnd hleaf hthree htree ⊢
  have hn : 0 < n := by omega
  have hdeg : ∀ v : Fin n, deg E v = if (v : ℕ) ∈ L then 1 else 3 := fun v => by
    rw [← ncard_neighborSet_eq v hs.1 hs.2]
    have h₁ := hleaf v
    have h₂ := hthree v
    rw [← ncard_neighborSet] at h₁ h₂
    split
    · next h => exact h₁.2 h
    · next h => exact h₂ (mt h₁.1 h)
  let G := TBRDistance.graph (n, E, L)
  have hdist : ∀ v : Fin n, G.dist ⟨0, hn⟩ v < n := fun v => by
    obtain ⟨p, hp, hl⟩ := htree.connected.exists_path_of_dist ⟨0, hn⟩ v
    exact hl ▸ hp.length_lt_natCard.trans_eq (Nat.card_fin n)
  refine ⟨(List.finRange n).map fun v : Fin n => ((v : ℕ), G.dist ⟨0, hn⟩ v), by simp, ?_, ?_⟩
  · intro d hd
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hd
    exact ⟨v.2, hdist v⟩
  simp only [treeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true, Bool.or_eq_true, lists_iff, List.mem_range,
    and_assoc, List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨hcard, simple_iff.1 hs, hm, fun v hv => ⟨hlt v hv, ?_⟩,
    fun v hv => ⟨hdeg ⟨v, by omega⟩, ⟨v, by omega⟩, rfl⟩, fun v => ?_⟩
  · rw [← List.nodup_iff_count_eq_one.1 hnd v hv, List.count_eq_countP]
    rfl
  · by_cases hv : v = ⟨0, hn⟩
    · exact Or.inl (by rw [hv])
    · obtain ⟨p, hp, hd⟩ := exists_parent htree.connected hv
      exact Or.inr ⟨p, Nat.lt_of_succ_le hd.le, (graph_adj.1 hp).2⟩

/-! ### Checking the final isomorphism -/

/-- The pairs `p` and `q` have the same first and the same second entries, or have distinct first
and distinct second entries, and these are listed as edges in `E` and `E'` both or neither. -/
private def agree (E E' : Edges) (p q : ℕ × ℕ) : Bool :=
  (decide (p.1 = q.1) && decide (p.2 = q.2)) || (!decide (p.1 = q.1) && !decide (p.2 = q.2) &&
    (has E (p.1, q.1) == has E' (p.2, q.2)))

/-- The check that the table `P` of pairs `(v, w)` is an isomorphism from the graph of `E` to the
graph of `E'`, both on the vertices `0, …, n - 1`, which takes the leaves `L` to the leaves `L'`,
in order. The list `U` holds the vertices. -/
private def isoOk (n : ℕ) (U : List ℕ) (E E' : Edges) (L L' : List ℕ) (P : List (ℕ × ℕ)) : Bool :=
  (U.all fun v => P.any fun p => decide (p.1 = v)) &&
  (P.all fun p => decide (p.2 < n) && P.all (agree E E' p)) &&
  (L.zip L').all fun x => P.any fun p => decide (p.1 = x.1) && decide (p.2 = x.2)

private theorem agree_iff {E E' : Edges} {p q : ℕ × ℕ} : agree E E' p q = true ↔
    p.1 = q.1 ∧ p.2 = q.2 ∨ p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ has E (p.1, q.1) = has E' (p.2, q.2) := by
  simp [agree, and_assoc]

/-- **Soundness of the isomorphism check.** -/
private theorem exists_iso_of_isoOk {m n : ℕ} {E E' : Edges} {L L' : List ℕ} {P : List (ℕ × ℕ)}
    (h : isoOk n (List.range n) E E' L L' P = true) {ℓ ℓ' : Fin m → Fin n}
    (hL : L.length = m) (hL' : L'.length = m) (hℓ : ∀ x : Fin m, (ℓ x : ℕ) = L[(x : ℕ)])
    (hℓ' : ∀ x : Fin m, (ℓ' x : ℕ) = L'[(x : ℕ)]) :
    ∃ e : edgeGraph n E ≃g edgeGraph n E',
      ∀ x, e (ℓ x) = ℓ' x := by
  simp only [isoOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_range, agree_iff] at h
  obtain ⟨⟨hU, hP⟩, hz⟩ := h
  choose g hg hgv using fun v : Fin n => hU v v.2
  let f : Fin n → Fin n := fun v => ⟨(g v).2, (hP _ (hg v)).1⟩
  have key : ∀ v w, v = w ∧ f v = f w ∨ v ≠ w ∧ f v ≠ f w ∧
      has E ((v : ℕ), (w : ℕ)) = has E' ((f v : ℕ), (f w : ℕ)) := fun v w => by
    have h := (hP _ (hg v)).2 _ (hg w)
    rw [hgv, hgv] at h
    simpa only [f, Fin.ext_iff, ne_eq] using h
  have hf : Function.Injective f := fun v w h => by
    rcases key v w with h' | h'
    exacts [h'.1, absurd h h'.2.1]
  refine ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun {v w} => ?_⟩, fun x => ?_⟩
  · change (edgeGraph n E').Adj (f v) (f w) ↔ _
    rw [graph_adj, graph_adj, hf.ne_iff]
    rcases key v w with h' | h'
    · simp [h'.1]
    · rw [h'.2.2]
  · have hmem : (L[(x : ℕ)], L'[(x : ℕ)]) ∈ L.zip L' := by
      have : (x : ℕ) < (L.zip L').length := by simp [hL, hL']
      simpa only [List.getElem_zip] using List.getElem_mem this
    obtain ⟨p, hp, hp₁, hp₂⟩ := hz _ hmem
    dsimp only at hp₁ hp₂
    refine Fin.ext ?_
    change (g (ℓ x)).2 = _
    rw [hℓ', ← hp₂]
    rcases (hP _ (hg (ℓ x))).2 _ hp with h' | h'
    exacts [h'.2, absurd (by rw [hgv, hℓ, hp₁]) h'.1]

/-- **Completeness of the isomorphism check.** -/
private theorem exists_isoOk {m n : ℕ} {E E' : Edges} {L L' : List ℕ} {ℓ ℓ' : Fin m → Fin n}
    (hL : L.length = m) (hL' : L'.length = m) (hℓ : ∀ x : Fin m, (ℓ x : ℕ) = L[(x : ℕ)])
    (hℓ' : ∀ x : Fin m, (ℓ' x : ℕ) = L'[(x : ℕ)])
    (e : edgeGraph n E ≃g edgeGraph n E')
    (he : ∀ x, e (ℓ x) = ℓ' x) : ∃ P : List (ℕ × ℕ), P.length = n ∧
      (∀ p ∈ P, p.1 < n ∧ p.2 < n) ∧ isoOk n (List.range n) E E' L L' P = true := by
  refine ⟨(List.finRange n).map fun v : Fin n => ((v : ℕ), (e v : ℕ)), by simp, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨v.2, (e v).2⟩
  simp only [isoOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_range, agree_iff, List.mem_map, List.mem_finRange, true_and,
    exists_exists_eq_and, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨⟨fun v hv => ⟨⟨v, hv⟩, rfl⟩, fun v => ⟨(e v).2, fun w => ?_⟩⟩, fun x hx => ?_⟩
  · by_cases hvw : v = w
    · exact Or.inl ⟨by rw [hvw], by rw [hvw]⟩
    · have h := e.map_adj_iff (v := v) (w := w)
      rw [graph_adj, graph_adj, e.injective.ne_iff] at h
      exact Or.inr ⟨fun h' => hvw (Fin.ext h'), fun h' => hvw (e.injective (Fin.ext h')),
        Bool.eq_iff_iff.2 ⟨fun h' => (h.2 ⟨hvw, h'⟩).2, fun h' => (h.1 ⟨hvw, h'⟩).2⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < m := by simp at hi; omega
    refine ⟨ℓ ⟨i, hi'⟩, ?_, ?_⟩
    · rw [hℓ, List.getElem_zip]
    · rw [he, hℓ', List.getElem_zip]

/-! ### The certificate check -/

/-- A certificate: the tables of `treeOk` for the two trees, the nni operations, and the table of
the final isomorphism. -/
private abbrev Cert := (List (ℕ × ℕ) × List (ℕ × ℕ)) × List Op × List (ℕ × ℕ)

/-- The check of the certificate `((D, D'), M, P)` for the trees `t` and `t'` on `m` taxa and the
bound `K`. -/
private def checkAt (m : ℕ) (t t' : TreeData) (K : ℕ) (D D' : List (ℕ × ℕ)) (M : List Op)
    (P : List (ℕ × ℕ)) : Bool :=
  treeOk m t D && treeOk m t' D' && decide (t.1 = t'.1) && !decide (K < M.length) &&
    (run t.2.1 M).2 &&
    isoOk t.1 (List.range (t.2.1.length + 1)) (run t.2.1 M).1 t'.2.1 t.2.2 t'.2.2 P

/-- The leaf of the taxon `x`, as a vertex of the graph of the edge list. -/
private def leafIn {m : ℕ} {t : TreeData} (h : IsPhyloTree m t) (x : Fin m) : Fin t.1 :=
  (TBRDistance.leafOf h x).1

private theorem leafIn_val {m : ℕ} {t : TreeData} (h : IsPhyloTree m t) (x : Fin m) :
    (leafIn h x : ℕ) = t.2.2[(x : ℕ)]'(by rw [h.length]; exact x.2) :=
  rfl

/-- **Soundness of the certificate check.** -/
private theorem checkAt_sound {m K : ℕ} {t t' : TreeData} {D D' : List (ℕ × ℕ)} {M : List Op}
    {P : List (ℕ × ℕ)} (h : checkAt m t t' K D D' M P = true) :
    WellFormed (m, t, t', K) ∧ NNIDistanceFeasible (m, t, t', K) := by
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, hn⟩, hK⟩, hrun⟩, hiso⟩ := h
  have ht := isPhyloTree_of_treeOk h₁
  have ht' := isPhyloTree_of_treeOk h₂
  refine ⟨⟨ht, ht'⟩, ht, ht', ?_⟩
  obtain ⟨n, E, L⟩ := t
  obtain ⟨n', E', L'⟩ := t'
  obtain rfl : n = n' := hn
  rw [length_add_one ht] at hiso
  have hmoves := moves_of_run M (proper ht) hrun
  obtain ⟨j, S, hj, hS⟩ := atMost_of_moves (T := toTree ht) (T₂ := toTree ht') hmoves
    (exists_iso_of_isoOk hiso ht.length ht'.length (leafIn_val ht) (leafIn_val ht'))
  exact ⟨j, S, by change j ≤ K; omega, hS⟩

/-- **Completeness of the certificate check.** -/
private theorem exists_checkAt {m K : ℕ} {t t' : TreeData}
    (h : NNIDistanceFeasible (m, t, t', K)) : ∃ D D' M P, checkAt m t t' K D D' M P = true ∧
      (D.length = t.1 ∧ ∀ d ∈ D, d.1 < t.1 ∧ d.2 < t.1) ∧
      (D'.length = t.1 ∧ ∀ d ∈ D', d.1 < t.1 ∧ d.2 < t.1) ∧
      (M.length ≤ t.1 * t.1 ∧ ∀ o ∈ M, (o.1.1 < t.1 ∧ o.1.2 < t.1) ∧ o.2.1 < t.1 ∧ o.2.2 < t.1) ∧
      P.length = t.1 ∧ ∀ p ∈ P, p.1 < t.1 ∧ p.2 < t.1 := by
  obtain ⟨ht, ht', h⟩ := h
  dsimp only at ht ht' h
  obtain ⟨k, hk, hk', H, hH, e, he⟩ := exists_moves_of_atMost h
  obtain ⟨D, hD, hDlt, hDok⟩ := exists_treeOk ht
  obtain ⟨D', hD', hDlt', hDok'⟩ := exists_treeOk ht'
  obtain ⟨n, E, L⟩ := t
  obtain ⟨n', E', L'⟩ := t'
  obtain rfl : n = n' := by
    have := Nat.card_congr e.toEquiv
    rwa [show Nat.card (toTree ht').V = n' from Nat.card_fin n',
      show Nat.card (toTree ht).V = n from Nat.card_fin n] at this
  obtain ⟨M, hM, hMlt, hrun, hMH⟩ := exists_run hH (proper ht) rfl
  subst hMH
  obtain ⟨P, hP, hPlt, hPok⟩ := exists_isoOk (E := (run E M).1) (E' := E') ht.length ht'.length
    (leafIn_val ht) (leafIn_val ht') e he
  rw [show Nat.card (toTree ht).V = n from Nat.card_fin n, ← hM] at hk'
  refine ⟨D, D', M, P, ?_, ⟨hD, hDlt⟩, ⟨hD', hDlt'⟩, ⟨hk', hMlt⟩, hP, hPlt⟩
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  rw [length_add_one ht]
  exact ⟨⟨⟨⟨⟨hDok, hDok'⟩, trivial⟩, by omega⟩, hrun⟩, hPok⟩

/-! ### The check runs in polynomial time -/

section Raw

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFst {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).1 := hf.comp .fst

private theorem rawSnd {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).2 := hf.comp .snd

/-- A function of the input, inside a test on the pairs of the input and a list entry. -/
private theorem rawCtx {f : α → γ} (hf : PolyRaw f) : PolyRaw fun q : α × β => f q.1 :=
  PolyRaw.fst.comp hf

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp .natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp .natLt

private theorem rawAnd {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a && g a := .boolOp Bool.and hf hg

private theorem rawOr {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a || g a := .boolOp Bool.or hf hg

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  .boolOp (fun b _ => !b) hf hf

/-- Counting the entries of a list that pass a test which may use the input. -/
private theorem rawCount {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).countP (p a) :=
  ((PolyRaw.listFlatMap (f := fun a b => if p a b then [true] else []) hl
    (.ite hp (.const [true]) .nil)).comp .length).congr fun a => by
      induction l a <;> simp_all [List.countP_cons, apply_ite List.length, Nat.add_comm]

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).any (p a) :=
  (rawLt (.const 0) (rawCount hl hp)).congr fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.countP_pos_iff, List.any_eq_true]

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) :=
  (rawEq (rawCount hl hp) (hl.comp .length)).congr fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.countP_eq_length, List.all_eq_true]

private theorem rawSame {e f : α → ℕ × ℕ} (he : PolyRaw e) (hf : PolyRaw f) :
    PolyRaw fun a => same (e a) (f a) :=
  rawOr (rawAnd (rawEq (rawFst he) (rawFst hf)) (rawEq (rawSnd he) (rawSnd hf)))
    (rawAnd (rawEq (rawFst he) (rawSnd hf)) (rawEq (rawSnd he) (rawFst hf)))

private theorem rawHas {E : α → Edges} {f : α → ℕ × ℕ} (hE : PolyRaw E) (hf : PolyRaw f) :
    PolyRaw fun a => has (E a) (f a) :=
  rawAny (p := fun a e => same (f a) e) hE (rawSame (rawCtx hf) .snd)

private theorem rawLists {L : α → List ℕ} {x : α → ℕ} (hL : PolyRaw L) (hx : PolyRaw x) :
    PolyRaw fun a => lists (L a) (x a) :=
  rawAny (p := fun a y => decide (y = x a)) hL (rawEq .snd (rawCtx hx))

private theorem rawVertices {E : α → Edges} (hE : PolyRaw E) :
    PolyRaw fun a => List.range ((E a).length + 1) :=
  ((PolyRaw.cons (.const (0, 0)) hE).comp .rangeLength).congr fun a => by rw [List.length_cons]

private theorem rawTreeOk {m : α → ℕ} {t : α → TreeData} {D : α → List (ℕ × ℕ)} (hm : PolyRaw m)
    (ht : PolyRaw t) (hD : PolyRaw D) : PolyRaw fun a => treeOk (m a) (t a) (D a) := by
  have hn := rawFst ht
  have hE := rawFst (rawSnd ht)
  have hL := rawSnd (rawSnd ht)
  have h₁ := rawEq ((hE.comp .length).comp .succ) hn
  have h₂ := rawAll (p := fun a e => decide (e.1 < (t a).1) && decide (e.2 < (t a).1) &&
      !decide (e.1 = e.2) && decide ((t a).2.1.countP (same e) = 1)) hE
    (rawAnd (rawAnd (rawAnd (rawLt (rawFst .snd) (rawCtx hn)) (rawLt (rawSnd .snd) (rawCtx hn)))
      (rawNot (rawEq (rawFst .snd) (rawSnd .snd))))
      (rawEq (rawCount (p := fun q f => same q.2 f) (rawCtx hE) (rawSame (rawCtx .snd) .snd))
        (.const 1)))
  have h₃ := rawEq (hL.comp .length) hm
  have h₄ := rawAll (p := fun a v => decide (v < (t a).1) &&
      decide ((t a).2.2.countP (fun w => decide (w = v)) = 1)) hL
    (rawAnd (rawLt .snd (rawCtx hn))
      (rawEq (rawCount (p := fun q w => decide (w = q.2)) (rawCtx hL) (rawEq .snd (rawCtx .snd)))
        (.const 1)))
  have h₅ := rawAll (p := fun a v =>
      decide (deg (t a).2.1 v = if lists (t a).2.2 v then 1 else 3) &&
        (D a).any fun d => decide (d.1 = v)) (rawVertices hE)
    (rawAnd
      (rawEq (rawCount (p := fun q e => decide (e.1 = q.2) || decide (e.2 = q.2)) (rawCtx hE)
          (rawOr (rawEq (rawFst .snd) (rawCtx .snd)) (rawEq (rawSnd .snd) (rawCtx .snd))))
        (.ite (rawLists (rawCtx hL) .snd) (.const 1) (.const 3)))
      (rawAny (p := fun q d => decide (d.1 = q.2)) (rawCtx hD)
        (rawEq (rawFst .snd) (rawCtx .snd))))
  have h₆ := rawAll (p := fun a d => decide (d.1 = 0) || (D a).any fun d' =>
      decide (d'.2 < d.2) && has (t a).2.1 (d.1, d'.1)) hD
    (rawOr (rawEq (rawFst .snd) (.const 0))
      (rawAny (p := fun (q : α × (ℕ × ℕ)) d' =>
          decide (d'.2 < q.2.2) && has (t q.1).2.1 (q.2.1, d'.1)) (rawCtx hD)
        (rawAnd (rawLt (rawSnd .snd) (rawSnd (rawCtx .snd)))
          (rawHas (rawCtx (rawCtx hE)) ((rawFst (rawCtx .snd)).pair (rawFst .snd))))))
  exact rawAnd (rawAnd (rawAnd (rawAnd (rawAnd h₁ h₂) h₃) h₄) h₅) h₆

private theorem rawAllowed {E : α → Edges} {o : α → Op} (hE : PolyRaw E) (ho : PolyRaw o) :
    PolyRaw fun a => allowed (E a) (o a) := by
  have hub := rawFst ho
  have hvc := rawSnd ho
  exact rawAnd (rawAnd (rawAnd (rawAnd (rawHas hE ((rawFst hub).pair (rawFst hvc))) (rawHas hE hub))
    (rawHas hE hvc)) (rawNot (rawEq (rawSnd hub) (rawFst hvc))))
    (rawNot (rawEq (rawSnd hvc) (rawFst hub)))

private theorem rawMoveEdge {o : α → Op} {e : α → ℕ × ℕ} (ho : PolyRaw o) (he : PolyRaw e) :
    PolyRaw fun a => moveEdge (o a) (e a) :=
  .ite (rawSame (rawFst ho) he) ((rawFst (rawFst ho)).pair (rawSnd (rawSnd ho)))
    (.ite (rawSame (rawSnd ho) he) ((rawFst (rawSnd ho)).pair (rawSnd (rawFst ho))) he)

private theorem rawStep : PolyRaw fun z : (Edges × Bool) × Op => step z.1 z.2 :=
  .pair (.listMap (f := fun z e => moveEdge z.2 e) (rawFst .fst) (rawMoveEdge (rawCtx .snd) .snd))
    (rawAnd (rawSnd .fst) (rawAllowed (rawFst .fst) .snd))

private theorem length_encode_le_of_mem {l : List α} {a : α} (h : a ∈ l) :
    (bitEncode a).length ≤ (bitEncode l).length := by
  have := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := delimit)
    (List.mem_map_of_mem (f := bitEncode) h))).length_le
  rw [← PolyRaw.encode_list, length_delimit] at this
  omega

private theorem length_encode_pair (p : ℕ × ℕ) :
    (bitEncode p).length = 2 * p.1.size + 1 + p.2.size := by
  simp [PolyRaw.encode_prod, length_delimit]

/-- Both numbers of the pair have at most `S` binary digits. -/
private def Short (S : ℕ) (p : ℕ × ℕ) : Prop := p.1.size ≤ S ∧ p.2.size ≤ S

private theorem length_encode_edges_le {S : ℕ} {E : Edges} (h : ∀ e ∈ E, Short S e) :
    (bitEncode E).length ≤ E.length * (6 * S + 3) := by
  refine (MinimumEquivalentDigraph.length_encode_list_le E (3 * S + 1) fun e he => ?_).trans
    (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨h₁, h₂⟩ := h e he
  rw [length_encode_pair]
  omega

/-- Played operations keep the number of edges, and use only the vertices that the edge list and
the operations contain. -/
private theorem short_foldl {S : ℕ} : ∀ (M : List Op) (s : Edges × Bool), (∀ e ∈ s.1, Short S e) →
    (∀ o ∈ M, Short S o.1 ∧ Short S o.2) →
    (M.foldl step s).1.length = s.1.length ∧ ∀ e ∈ (M.foldl step s).1, Short S e
  | [], _, hs, _ => ⟨rfl, hs⟩
  | o :: M, s, hs, hM => by
    obtain ⟨⟨h₁, h₂⟩, hM⟩ := List.forall_mem_cons.1 hM
    have h : ∀ e ∈ (step s o).1, Short S e := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
      unfold moveEdge
      split
      · exact ⟨h₁.1, h₂.2⟩
      · split
        · exact ⟨h₂.1, h₁.2⟩
        · exact hs f hf
    obtain ⟨h₃, h₄⟩ := short_foldl M (step s o) h hM
    exact ⟨h₃.trans (List.length_map _), h₄⟩

private theorem rawRun {E : α → Edges} {M : α → List Op} (hE : PolyRaw E) (hM : PolyRaw M) :
    PolyRaw fun a => run (E a) (M a) := by
  refine ((hE.pair (.const true)).pair hM).comp (PolyRaw.foldl (f := fun z => step z.1 z.2) rawStep
    (.C 2 * (.X * (.C 6 * .X + .C 3)) + .C 2) fun s M => ?_)
  obtain ⟨E, b⟩ := s
  set S := (bitEncode ((E, b), M)).length with hS
  rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_prod,
    List.length_append, length_delimit] at hS
  dsimp only at hS
  have h₁ : ∀ e ∈ E, Short S e := fun e he => by
    have := length_encode_le_of_mem he
    rw [length_encode_pair] at this
    exact ⟨by omega, by omega⟩
  have h₂ : ∀ o ∈ M, Short S o.1 ∧ Short S o.2 := fun o ho => by
    have := length_encode_le_of_mem ho
    rw [PolyRaw.encode_prod, List.length_append, length_delimit, length_encode_pair,
      length_encode_pair] at this
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  obtain ⟨h₃, h₄⟩ := short_foldl M (E, b) h₁ h₂
  have h₅ := length_encode_edges_le h₄
  have h₆ : E.length ≤ S := (PolyRaw.length_le_encode_list E).trans (by omega)
  rw [h₃] at h₅
  have h₇ := h₅.trans (Nat.mul_le_mul_right (6 * S + 3) h₆)
  rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_bool]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    List.length_singleton]
  change 2 * (bitEncode (M.foldl step (E, b)).1).length + 1 + 1 ≤ _
  omega

private theorem rawAgree {E E' : α → Edges} {p q : α → ℕ × ℕ} (hE : PolyRaw E) (hE' : PolyRaw E')
    (hp : PolyRaw p) (hq : PolyRaw q) : PolyRaw fun a => agree (E a) (E' a) (p a) (q a) := by
  have h₁ := rawEq (rawFst hp) (rawFst hq)
  have h₂ := rawEq (rawSnd hp) (rawSnd hq)
  exact rawOr (rawAnd h₁ h₂) (rawAnd (rawAnd (rawNot h₁) (rawNot h₂)) (.boolOp (· == ·)
    (rawHas hE ((rawFst hp).pair (rawFst hq))) (rawHas hE' ((rawSnd hp).pair (rawSnd hq)))))

private theorem rawIsoOk {n : α → ℕ} {U L L' : α → List ℕ} {E E' : α → Edges}
    {P : α → List (ℕ × ℕ)} (hn : PolyRaw n) (hU : PolyRaw U) (hE : PolyRaw E) (hE' : PolyRaw E')
    (hL : PolyRaw L) (hL' : PolyRaw L') (hP : PolyRaw P) :
    PolyRaw fun a => isoOk (n a) (U a) (E a) (E' a) (L a) (L' a) (P a) := by
  have h₁ := rawAll (p := fun a v => (P a).any fun p => decide (p.1 = v)) hU
    (rawAny (p := fun q p => decide (p.1 = q.2)) (rawCtx hP) (rawEq (rawFst .snd) (rawCtx .snd)))
  have h₂ := rawAll (p := fun a p => decide (p.2 < n a) && (P a).all (agree (E a) (E' a) p)) hP
    (rawAnd (rawLt (rawSnd .snd) (rawCtx hn))
      (rawAll (p := fun q p => agree (E q.1) (E' q.1) q.2 p) (rawCtx hP)
        (rawAgree (rawCtx (rawCtx hE)) (rawCtx (rawCtx hE')) (rawCtx .snd) .snd)))
  have h₃ := rawAll (p := fun a x => (P a).any fun p => decide (p.1 = x.1) && decide (p.2 = x.2))
    ((hL.pair hL').comp .zip)
    (rawAny (p := fun (q : α × (ℕ × ℕ)) p => decide (p.1 = q.2.1) && decide (p.2 = q.2.2))
      (rawCtx hP) (rawAnd (rawEq (rawFst .snd) (rawFst (rawCtx .snd)))
        (rawEq (rawSnd .snd) (rawSnd (rawCtx .snd)))))
  exact rawAnd (rawAnd h₁ h₂) h₃

/-- The check of a certificate for an instance. -/
private def check (z : NNIDistanceInstance × Cert) : Bool :=
  checkAt z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2

private theorem rawCheck : PolyRaw check := by
  have hi : PolyRaw fun z : NNIDistanceInstance × Cert => z.1 := .fst
  have hw : PolyRaw fun z : NNIDistanceInstance × Cert => z.2 := .snd
  have hm := rawFst hi
  have ht := rawFst (rawSnd hi)
  have ht' := rawFst (rawSnd (rawSnd hi))
  have hK := rawSnd (rawSnd (rawSnd hi))
  have hM := rawFst (rawSnd hw)
  have hrun := rawRun (rawFst (rawSnd ht)) hM
  exact rawAnd (rawAnd (rawAnd (rawAnd (rawAnd
    (rawTreeOk hm ht (rawFst (rawFst hw))) (rawTreeOk hm ht' (rawSnd (rawFst hw))))
    (rawEq (rawFst ht) (rawFst ht'))) (rawNot (rawLt hK (hM.comp .length)))) (rawSnd hrun))
    (rawIsoOk (rawFst ht) (rawVertices (rawFst (rawSnd ht))) (rawFst hrun) (rawFst (rawSnd ht'))
      (rawSnd (rawSnd ht)) (rawSnd (rawSnd ht')) (rawSnd (rawSnd hw)))

end Raw

/-! ### Membership in NP -/

/-- Encodings of `α` can be recognized and brought into canonical form in polynomial time. -/
private def Readable (α : Type) [BitstringEncoding α] : Prop :=
  PolyCanonical α ∧ FrameLoop.PolyDecodable α

private theorem Readable.nat : Readable ℕ := ⟨polyCanonical_nat, FrameLoop.polyDecodable_nat⟩

private theorem Readable.prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (h : Readable α) (h' : Readable β) : Readable (α × β) :=
  ⟨polyCanonical_prod h.1 h'.1, FrameLoop.polyDecodable_prod h.2 h'.2⟩

private theorem Readable.list {α : Type} [BitstringEncoding α] (h : Readable α) :
    Readable (List α) :=
  ⟨polyCanonical_list h.1, FrameLoop.polyDecodable_list h.2⟩

/-- **The verifier.** It decodes the instance `q.1` and the certificate `q.2` and runs the check;
it rejects when one of them does not decode. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := NNIDistanceInstance × Cert) (delimit q.1 ++ q.2)).elim false check

private theorem polyVerify : IsPolyTime verify := by
  have hpair := Readable.nat.prod .nat
  have htree : Readable TreeData := .prod .nat (.prod hpair.list (.list .nat))
  have h : Readable (NNIDistanceInstance × Cert) :=
    .prod (.prod .nat (.prod htree (.prod htree .nat)))
      (.prod (.prod hpair.list hpair.list) (.prod (hpair.prod hpair).list hpair.list))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine PHCollapse.polyFromRaw ((FrameLoop.polyPack (FrameLoop.polyFirstFrame.comp hu)
    (FrameLoop.polyAfterFrame.comp hu)).comp (PolyRaw.decodeElim h.1 h.2 rawCheck false))
    fun q => ?_
  rw [PolyRaw.encode_prod]
  simp only [Function.comp_apply, FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem verify_iff {x w : List Bool} : verify (x, w) = true ↔
    ∃ i c, bitDecode (α := NNIDistanceInstance) x = some i ∧ bitDecode (α := Cert) w = some c ∧
      check (i, c) = true := by
  have hfields : ∀ i c, bitDecode (α := NNIDistanceInstance × Cert) (delimit x ++ w) =
      some (i, c) → bitDecode x = some i ∧ bitDecode w = some c := fun i c h => by
    simpa only [FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit] using
      FrameLoop.decode_pair_fields h
  constructor
  · intro h
    cases hd : bitDecode (α := NNIDistanceInstance × Cert) (delimit x ++ w) with
    | none => simp [verify, hd] at h
    | some z =>
      obtain ⟨h₁, h₂⟩ := hfields z.1 z.2 hd
      exact ⟨z.1, z.2, h₁, h₂, by simpa [verify, hd] using h⟩
  · rintro ⟨i, c, hx, hw, h⟩
    have hs : (bitDecode (α := NNIDistanceInstance × Cert) (delimit x ++ w)).isSome := by
      rw [FrameLoop.decode_pair_isSome, FrameLoop.firstFrame_delimit,
        FrameLoop.afterFrame_delimit, undelimit_delimit, hx, hw]
      rfl
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨h₁, h₂⟩ := hfields z.1 z.2 hz
    obtain rfl : z = (i, c) := Prod.ext (Option.some.inj (h₁.symm.trans hx))
      (Option.some.inj (h₂.symm.trans hw))
    simpa [verify, hz] using h

/-- The number of vertices of the first tree is at most the length of the instance plus one. -/
private theorem vertices_le {x : List Bool} {m K : ℕ} {t t' : TreeData}
    (hx : bitDecode x = some (m, t, t', K)) (ht : IsPhyloTree m t) : t.1 ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, s, rfl, hq, -⟩ := decoded_pair_parts hr
  obtain ⟨n, E, L⟩ := t
  have h₁ := decoded_middle_list_length_le hq
  have h₂ := length_add_one ht
  dsimp only at h₂ ⊢
  simp only [List.length_append, length_delimit]
  omega

/-- **The certificate is short.** -/
private theorem length_encode_cert_le {N : ℕ} (hN : 0 < N) {D D' P : List (ℕ × ℕ)} {M : List Op}
    (hD : D.length ≤ N ∧ ∀ d ∈ D, d.1 < N ∧ d.2 < N)
    (hD' : D'.length ≤ N ∧ ∀ d ∈ D', d.1 < N ∧ d.2 < N)
    (hM : M.length ≤ N * N ∧ ∀ o ∈ M, (o.1.1 < N ∧ o.1.2 < N) ∧ o.2.1 < N ∧ o.2.2 < N)
    (hP : P.length ≤ N ∧ ∀ p ∈ P, p.1 < N ∧ p.2 < N) :
    (bitEncode (((D, D'), M, P) : Cert)).length ≤ 121 * N ^ 3 := by
  have hsize : ∀ a, a < N → a.size ≤ N := fun a ha =>
    Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
  have hlist : ∀ l : List (ℕ × ℕ), (l.length ≤ N ∧ ∀ d ∈ l, d.1 < N ∧ d.2 < N) →
      (bitEncode l).length ≤ N * (6 * N + 3) := fun l hl =>
    (length_encode_edges_le fun e he => ⟨hsize _ (hl.2 e he).1, hsize _ (hl.2 e he).2⟩).trans
      (Nat.mul_le_mul_right _ hl.1)
  have hops : (bitEncode M).length ≤ N * N * (2 * (9 * N + 4) + 1) :=
    (MinimumEquivalentDigraph.length_encode_list_le M (9 * N + 4) fun o ho => by
      rw [PolyRaw.encode_prod, List.length_append, length_delimit, length_encode_pair,
        length_encode_pair]
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hM.2 o ho
      have := hsize _ h₁
      have := hsize _ h₂
      have := hsize _ h₃
      have := hsize _ h₄
      omega).trans (Nat.mul_le_mul_right _ hM.1)
  have h₁ := hlist D hD
  have h₂ := hlist D' hD'
  have h₃ := hlist P hP
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
  have e₁ : N * (6 * N + 3) = 6 * N ^ 2 + 3 * N := by ring
  have e₂ : N * N * (2 * (9 * N + 4) + 1) = 18 * N ^ 3 + 9 * N ^ 2 := by ring
  have e₃ : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN (by omega)
  have e₄ : N ≤ N ^ 3 := Nat.le_self_pow (by omega) N
  omega

/-- **NNI DISTANCE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem nniDistance_mem_NP :
    nniDistanceDec ∈ Cslib.Complexity.NP := by
  refine ⟨.C 121 * (.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro h
    unfold nniDistanceDec at h
    cases hx : bitDecode (α := NNIDistanceInstance) x with
    | none => simp [hx] at h
    | some i =>
      obtain ⟨m, t, t', K⟩ := i
      simp only [hx, decide_eq_true_eq] at h
      obtain ⟨D, D', M, P, hok, hD, hD', hM, hP⟩ := exists_checkAt h.2
      have hn := vertices_le hx h.1.1
      have hlt : ∀ {a}, a < t.1 → a < x.length + 1 := fun ha => ha.trans_le hn
      refine ⟨bitEncode (((D, D'), M, P) : Cert), ?_, verify_iff.2 ⟨_, _, hx, bitDecode_bitEncode _,
        hok⟩⟩
      simpa using length_encode_cert_le (Nat.succ_pos x.length)
        ⟨hD.1.trans_le hn, fun d hd => ⟨hlt (hD.2 d hd).1, hlt (hD.2 d hd).2⟩⟩
        ⟨hD'.1.trans_le hn, fun d hd => ⟨hlt (hD'.2 d hd).1, hlt (hD'.2 d hd).2⟩⟩
        ⟨hM.1.trans (Nat.mul_le_mul hn hn), fun o ho => ⟨⟨hlt (hM.2 o ho).1.1, hlt (hM.2 o ho).1.2⟩,
          hlt (hM.2 o ho).2.1, hlt (hM.2 o ho).2.2⟩⟩
        ⟨hP.1.trans_le hn, fun p hp => ⟨hlt (hP.2 p hp).1, hlt (hP.2 p hp).2⟩⟩
  · rintro ⟨w, -, h⟩
    obtain ⟨⟨m, t, t', K⟩, c, hx, -, h⟩ := verify_iff.1 h
    unfold nniDistanceDec
    simp only [hx, decide_eq_true_eq]
    exact checkAt_sound h

end MetaMathlibExt.Complexity.NPComplete.NNIDistance
