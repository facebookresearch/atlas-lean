/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import Mathlib.Order.SuccPred.Fin

/-!
# SAT reduces to TREEWIDTH OF CO-BIPARTITE GRAPHS

Karp's reduction turns a CNF formula into a CLIQUE instance, which asks for a clique of size `k` in
a graph `G` on the vertices `0, …, n - 1`. The reduction from CLIQUE to TREEWIDTH OF CO-BIPARTITE
GRAPHS is derived here. Malformed inputs and instances with `n < k` go to a fixed no-instance.
Otherwise add an isolated vertex `n` to `G` and build a graph that consists of two cliques and some
edges between them.

* The left clique has a block of `k (2 k + 1)` vertices for each of the vertices `0, …, n`.
* The right clique has a vertex `((u, v), c)` for all `u, v ≤ n` and `c ≤ k`. It is joined to the
  blocks of `u` and of `v`. If `c = k`, `u < v` and `(u, v)` is not an edge of `G`, it is joined to
  all the other blocks as well.

CLIQUE instances write `n` and `k` in unary, so this takes polynomial time.

A tree decomposition has a bag that contains the right clique and a bag that contains the left
clique. On the path from the first to the second, left vertices only enter, right vertices only
leave, and a left and a right vertex that are adjacent share a bag. So the blocks can be ordered in
such a way that, for every block, some bag contains it, the blocks before it, and the right vertices
joined to it or to a later block. Conversely, for any order of the blocks, these sets are the bags
of a path decomposition. So the treewidth is at most `K` exactly when, for some order, these sets
have at most `K + 1` elements (`treewidth_blockGraph`).

Fix a block, and let `U` be the set of the `j` blocks before it. The right vertices left out of its
set are the `((u, v), c)` with `u, v ∈ U` that are not joined to all the blocks. Their number is at
least `k j²` and at most `(k + 1) j²`, and it is `(k + 1) j²` exactly when `U` is a clique. The
bound of the new instance is such that a set with `j = k` respects it exactly when `U` is a clique.
If the blocks of a clique of size `k` come first, all the other sets respect it too
(`treewidth_gadget`).

For the underlying NP-hardness result:
S. Arnborg, D. G. Corneil and A. Proskurowski, *Complexity of finding embeddings in a k-tree*,
SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024;
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, *Treewidth is NP-complete on cubic graphs*, Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031), Section 2 and Corollary 3.2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

open Finset SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-! ### Treewidth of two joined cliques -/

section Order

variable {n K : ℕ} {W Q : Type}

-- Follow the path from a bag that contains the right clique to one that contains the left clique.
private theorem bags_between {α β : Type} [Finite α] [Finite β] {G : SimpleGraph (α ⊕ β)}
    (hl : ∀ a a', a ≠ a' → G.Adj (.inl a) (.inl a'))
    (hr : ∀ b b', b ≠ b' → G.Adj (.inr b) (.inr b')) (h : TreewidthAtMost G K) :
    ∃ (M : ℕ) (γ : ℕ → Finset (α ⊕ β)), (∀ i, (γ i).card ≤ K + 1) ∧
      (∀ a, .inl a ∈ γ M) ∧ (∀ b, .inr b ∈ γ 0) ∧
      (∀ a i j, i ≤ j → .inl a ∈ γ i → .inl a ∈ γ j) ∧
      (∀ b i j, i ≤ j → .inr b ∈ γ j → .inr b ∈ γ i) ∧
      ∀ a b, G.Adj (.inl a) (.inr b) → ∃ i, .inl a ∈ γ i ∧ .inr b ∈ γ i := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨N, T, δ, ⟨hT, hv, he, hc⟩, hw⟩ := h
  have hpath {x y z} {p : T.Walk x y} (hp : p.IsPath) (hz : z ∈ p.support) (v)
      (hx : v ∈ δ x) (hy : v ∈ δ y) : v ∈ δ z :=
    mem_of_path_of_connected_induce hT.isAcyclic (hc v) hx hy hp hz
  let D : G.TreeDecomposition :=
    { ι := Fin N, T, isTree := hT, bag := fun x => δ x, cover := hv, edge_mem := he
      coherent := fun _ _ _ _ hp hz v hv => hpath hp hz v hv.1 hv.2 }
  obtain ⟨x, hx⟩ := D.exists_bag_superset (univ.map ⟨.inr, Sum.inr_injective⟩) (by simpa using hr)
  obtain ⟨y, hy⟩ := D.exists_bag_superset (univ.map ⟨.inl, Sum.inl_injective⟩) (by simpa using hl)
  replace hx (b : β) : .inr b ∈ δ x := hx (by simp)
  replace hy (a : α) : .inl a ∈ δ y := hy (by simp)
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
  refine ⟨p.length, fun i => δ (p.getVert i), fun i => hw _, fun a => by simpa using hy a,
    fun b => by simpa using hx b, fun a i j hij ha => hpath (hp.drop i) ?_ _ ha (hy a),
    fun b i j hij hb => hpath (hp.take j) ?_ _ (hx b) hb, fun a b hab => ?_⟩
  · rw [← Nat.add_sub_of_le hij, ← Walk.drop_getVert]
    exact Walk.getVert_mem_support _ _
  · rw [← Nat.min_eq_right hij, ← Walk.take_getVert]
    exact Walk.getVert_mem_support _ _
  · obtain ⟨t, ha, hb⟩ := he _ _ hab
    -- The path and the subtrees of `a` and `b` meet pairwise, hence in one node.
    obtain ⟨z, hz⟩ := hT.exists_forall_mem_of_pairwise_inter_nonempty
      {{z | .inl a ∈ δ z}, {z | .inr b ∈ δ z}, {z | z ∈ p.support}}
      (by simpa using ⟨hc _, hc _, p.connected_induce_support⟩) (by
        have h₁ : ({z | .inl a ∈ δ z} ∩ {z | .inr b ∈ δ z}).Nonempty := ⟨t, ha, hb⟩
        have h₂ : ({z | .inl a ∈ δ z} ∩ {z | z ∈ p.support}).Nonempty := ⟨y, hy a, by simp⟩
        have h₃ : ({z | .inr b ∈ δ z} ∩ {z | z ∈ p.support}).Nonempty := ⟨x, hx b, by simp⟩
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Set.inter_self]
        exact ⟨⟨h₁.left, h₁, h₂⟩, ⟨Set.inter_comm _ _ ▸ h₁, h₁.right, h₃⟩,
          Set.inter_comm _ _ ▸ h₂, Set.inter_comm _ _ ▸ h₃, h₃.right⟩)
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hz
    obtain ⟨i, rfl, -⟩ := Walk.mem_support_iff_exists_getVert.mp hz.2.2
    exact ⟨i, hz.1, hz.2.1⟩

private theorem connected_induce_pathGraph {S : Set (Fin (n + 1))} (hS : S.OrdConnected)
    (hne : S.Nonempty) : ((pathGraph (n + 1)).induce S).Connected := by
  have h : (pathGraph (n + 1)).induce S = hasse S := by
    ext a b
    have h (a b : S) : a.1 ⋖ b.1 ↔ a ⋖ b :=
      Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ S)) (by simpa)
    simp [pathGraph, h]
  have := hne.to_subtype
  exact h ▸ ⟨preconnected_hasse_of_succOrder _⟩

-- Sort the blocks by `f`.
private theorem exists_order (f : Fin (n + 1) → ℕ) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), ∀ u v, e u ≤ e v → f u ≤ f v :=
  ⟨(Tuple.sort f).symm, fun u v h => by simpa using Tuple.monotone_sort f h⟩

-- The left clique consists of the blocks `{v} × W`, and `Q` is the right clique. `touch v b` joins
-- the whole block of `v` to the right vertex `b`.
private def blockGraph (touch : Fin (n + 1) → Q → Prop) :
    SimpleGraph ((Fin (n + 1) × W) ⊕ Q) where
  Adj
    | .inl a, .inl a' => a ≠ a'
    | .inr b, .inr b' => b ≠ b'
    | .inl a, .inr b => touch a.1 b
    | .inr b, .inl a => touch a.1 b
  symm := ⟨fun p q h => by
    rcases p with p | p <;> rcases q with q | q <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun p h => by rcases p with p | p <;> exact h rfl⟩

variable [Fintype W] [Fintype Q]

-- The block `v`, the blocks in `U`, and the right vertices joined to a block outside `U`.
open Classical in
private noncomputable def bag (touch : Fin (n + 1) → Q → Prop) (U : Finset (Fin (n + 1)))
    (v : Fin (n + 1)) : Finset ((Fin (n + 1) × W) ⊕ Q) :=
  (insert v U ×ˢ univ).disjSum (univ.filter fun b => ∃ u ∉ U, touch u b)

private theorem treewidth_blockGraph {touch : Fin (n + 1) → Q → Prop} (ht : ∀ b, ∃ u, touch u b) :
    TreewidthAtMost (blockGraph (W := W) touch) K ↔
      ∃ e : Fin (n + 1) ≃ Fin (n + 1), ∀ v,
        (bag (W := W) touch (univ.filter fun u => e u < e v) v).card ≤ K + 1 := by
  classical
  constructor
  · intro h
    obtain ⟨M, γ, hw, hM, h0, hup, hdown, hadj⟩ := bags_between
      (G := blockGraph (W := W) touch) (fun _ _ h => h) (fun _ _ h => h) h
    -- Order the blocks by the first bag on the path that contains the whole block.
    have hD (v : Fin (n + 1)) : ∃ i, ∀ r, Sum.inl (v, r) ∈ γ i := ⟨M, fun r => hM _⟩
    obtain ⟨e, he⟩ := exists_order fun v => Nat.find (hD v)
    refine ⟨e, fun v => (card_le_card ?_).trans (hw (Nat.find (hD v)))⟩
    rintro (⟨u, r⟩ | b) hz
    · simp only [bag, inl_mem_disjSum, mem_product, mem_insert, mem_filter, mem_univ, true_and,
        and_true] at hz
      exact hup _ _ _ (he u v (hz.elim (fun h => (congrArg e h).le) le_of_lt))
        (Nat.find_spec (hD u) r)
    · simp only [bag, inr_mem_disjSum, mem_filter, mem_univ, true_and, not_lt] at hz
      obtain ⟨u, hvu, hub⟩ := hz
      have hle := he v u hvu
      rcases Nat.eq_zero_or_pos (Nat.find (hD v)) with h | h
      · rw [h]; exact h0 b
      -- A vertex of the block `u` is missing just before, so `b` stays at least until now.
      obtain ⟨r, hr⟩ := not_forall.mp (Nat.find_min (hD u) (m := Nat.find (hD v) - 1) (by omega))
      obtain ⟨i, hi, hb⟩ := hadj (u, r) b hub
      exact hdown b _ i (by by_contra hlt; exact hr (hup _ i _ (by omega) hi)) hb
  · rintro ⟨e, he⟩
    let δ (i : Fin (n + 1)) := bag (W := W) touch (univ.filter fun u => e u < i) (e.symm i)
    have hl (a : Fin (n + 1) × W) (i) : Sum.inl a ∈ δ i ↔ e a.1 ≤ i := by
      simp [δ, bag, Equiv.eq_symm_apply, le_iff_eq_or_lt]
    have hr (b : Q) (i) : Sum.inr b ∈ δ i ↔ ∃ u, i ≤ e u ∧ touch u b := by
      simp [δ, bag]
    refine ⟨n + 1, pathGraph (n + 1), δ, ⟨isTree_pathGraph_add_one n, ?_, ?_, ?_⟩, fun i => ?_⟩
    · rintro (a | b)
      · exact ⟨e a.1, (hl _ _).mpr le_rfl⟩
      · obtain ⟨u, hu⟩ := ht b
        exact ⟨e u, (hr _ _).mpr ⟨u, le_rfl, hu⟩⟩
    · rintro (a | b) (a' | b') h
      · exact ⟨Fin.last n, (hl _ _).mpr (Fin.le_last _), (hl _ _).mpr (Fin.le_last _)⟩
      · exact ⟨e a.1, (hl _ _).mpr le_rfl, (hr _ _).mpr ⟨_, le_rfl, h⟩⟩
      · exact ⟨e a'.1, (hr _ _).mpr ⟨_, le_rfl, h⟩, (hl _ _).mpr le_rfl⟩
      · obtain ⟨u, hu⟩ := ht b
        obtain ⟨u', hu'⟩ := ht b'
        exact ⟨0, (hr _ _).mpr ⟨u, Fin.zero_le _, hu⟩, (hr _ _).mpr ⟨u', Fin.zero_le _, hu'⟩⟩
    · rintro (a | b)
      · refine connected_induce_pathGraph ⟨fun i hi j _ k hk => ?_⟩ ⟨e a.1, (hl _ _).mpr le_rfl⟩
        exact (hl _ _).mpr (((hl _ _).mp hi).trans hk.1)
      · obtain ⟨u, hu⟩ := ht b
        refine connected_induce_pathGraph ⟨fun i _ j hj k hk => ?_⟩
          ⟨e u, (hr _ _).mpr ⟨u, le_rfl, hu⟩⟩
        obtain ⟨v, hv, hvb⟩ := (hr _ _).mp hj
        exact (hr _ _).mpr ⟨v, hk.2.trans hv, hvb⟩
    · simpa [δ] using he (e.symm i)

end Order

/-! ### The gadget -/

section Gadget

variable {n k : ℕ} {bad : Fin (n + 1) → Fin (n + 1) → Prop}

-- Whether the block `x` is joined to the right vertex `((u, v), c)`, when `bad` holds for the pairs
-- whose right vertex with `c = k` is joined to every block.
private def touch (bad : Fin (n + 1) → Fin (n + 1) → Prop) (x : Fin (n + 1))
    (b : (Fin (n + 1) × Fin (n + 1)) × Fin (k + 1)) : Prop :=
  x = b.1.1 ∨ x = b.1.2 ∨ (b.2 = Fin.last k ∧ bad b.1.1 b.1.2)

-- The number of vertices of a block.
private def twins (k : ℕ) : ℕ := k * (2 * k + 1)

private def bound (n k : ℕ) : ℕ := (k + 1) * ((n + 1) * (n + 1) + k * k + k) - 1

-- The right vertices that `bag` leaves out.
open Classical in
private noncomputable def idle (bad : Fin (n + 1) → Fin (n + 1) → Prop)
    (U : Finset (Fin (n + 1))) : Finset ((Fin (n + 1) × Fin (n + 1)) × Fin (k + 1)) :=
  univ.filter fun b => ¬∃ u ∉ U, touch bad u b

private theorem card_bag_add_card_idle {U : Finset (Fin (n + 1))} {v : Fin (n + 1)} (hv : v ∉ U) :
    (bag (W := Fin (twins k)) (touch (k := k) bad) U v).card + (idle (k := k) bad U).card =
      (U.card + 1) * (k * (2 * k + 1)) + (n + 1) * (n + 1) * (k + 1) := by
  classical
  have h := card_filter_add_card_filter_not (s := (univ : Finset ((Fin (n + 1) × Fin (n + 1)) ×
    Fin (k + 1)))) (fun b => ∃ u ∉ U, touch bad u b)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h
  rw [bag, card_disjSum, card_product, card_insert_of_notMem hv, card_univ, Fintype.card_fin,
    idle, add_assoc, h, twins]

private theorem idle_subset {U : Finset (Fin (n + 1))} :
    idle (k := k) bad U ⊆ (U ×ˢ U) ×ˢ univ := by
  rintro ⟨⟨u, v⟩, c⟩ h
  simp only [idle, mem_filter, mem_univ, true_and, not_exists, not_and] at h
  simp only [mem_product, mem_univ, and_true]
  exact ⟨by_contra fun hu => h u hu (.inl rfl), by_contra fun hv => h v hv (.inr (.inl rfl))⟩

private theorem card_idle_ge {U S : Finset (Fin (n + 1))} (hS : ∀ u ∈ S, ∀ v ∈ S, ¬bad u v) :
    k * (U.card * U.card) + (U ∩ S).card * (U ∩ S).card ≤ (idle (k := k) bad U).card := by
  classical
  let A : Finset ((Fin (n + 1) × Fin (n + 1)) × Fin (k + 1)) :=
    (U ×ˢ U) ×ˢ univ.erase (Fin.last k)
  let B : Finset ((Fin (n + 1) × Fin (n + 1)) × Fin (k + 1)) :=
    ((U ∩ S) ×ˢ (U ∩ S)) ×ˢ {Fin.last k}
  have hd : Disjoint A B := by
    simp only [A, B, Finset.disjoint_left, mem_product, mem_erase, mem_singleton]
    exact fun b h h' => h.2.1 h'.2
  have hsub : A ∪ B ⊆ idle bad U := by
    rintro ⟨⟨u, v⟩, c⟩ h
    simp only [A, B, mem_union, mem_product, mem_erase, mem_univ, and_true, mem_singleton,
      mem_inter] at h
    simp only [idle, touch, mem_filter, mem_univ, true_and, not_exists, not_and, not_or]
    rcases h with ⟨⟨hu, hv⟩, hc⟩ | ⟨⟨⟨hu, hu'⟩, hv, hv'⟩, rfl⟩
    · exact fun x hx => ⟨fun h => hx (h ▸ hu), fun h => hx (h ▸ hv), fun h => (hc h).elim⟩
    · exact fun x hx => ⟨fun h => hx (h ▸ hu), fun h => hx (h ▸ hv), fun _ => hS u hu' v hv'⟩
  refine le_trans (le_of_eq ?_) (card_le_card hsub)
  rw [card_union_of_disjoint hd]
  simp [A, B, mul_comm]

private theorem treewidth_gadget (hk : k ≤ n) :
    TreewidthAtMost (blockGraph (W := Fin (twins k)) (touch (k := k) bad)) (bound n k) ↔
      ∃ S : Finset (Fin (n + 1)), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬bad u v := by
  classical
  have hbound : bound n k + 1 = (k + 1) * ((n + 1) * (n + 1) + k * k + k) :=
    Nat.sub_add_cancel (Nat.mul_pos (by omega) (by positivity))
  rw [treewidth_blockGraph fun b => ⟨b.1.1, .inl rfl⟩, hbound]
  constructor
  · -- The first `k` blocks leave out `(k + 1) k²` right vertices, as many as possible.
    rintro ⟨e, he⟩
    let v := e.symm ⟨k, by omega⟩
    let U := univ.filter fun u => e u < e v
    have hU : U.card = k := by
      have h : U = (Iio (⟨k, by omega⟩ : Fin (n + 1))).map e.symm.toEmbedding := by
        ext u
        simp [U, v]
      rw [h, card_map, Fin.card_Iio]
    have hvU : v ∉ U := by simp [U]
    have hcount := card_bag_add_card_idle (k := k) (bad := bad) hvU
    have hw : (bag _ U v).card ≤ _ := he v
    have hcard : (idle (k := k) bad U).card = ((U ×ˢ U) ×ˢ (univ : Finset (Fin (k + 1)))).card := by
      refine le_antisymm (card_le_card idle_subset) ?_
      rw [card_product, card_product, hU, card_univ, Fintype.card_fin]
      rw [hU] at hcount
      nlinarith
    refine ⟨U, hU, fun x hx y hy hb => ?_⟩
    have hm : ((x, y), Fin.last k) ∈ idle (k := k) bad U := by
      rw [eq_of_subset_of_card_le idle_subset hcard.ge]
      simp [hx, hy]
    simp only [idle, mem_filter, mem_univ, true_and, not_exists, not_and] at hm
    exact hm v hvU (.inr (.inr ⟨rfl, hb⟩))
  · -- Put the blocks of `S` first. Then the blocks before a given one lie in `S` or contain `S`.
    rintro ⟨S, hSk, hS⟩
    obtain ⟨e, he⟩ := exists_order fun x => if x ∈ S then 0 else 1
    refine ⟨e, fun v => ?_⟩
    let U := univ.filter fun u => e u < e v
    have hcount := card_bag_add_card_idle (k := k) (bad := bad) (U := U) (v := v) (by simp [U])
    have hidle := card_idle_ge (k := k) (U := U) hS
    change (bag _ U v).card ≤ _
    by_cases hv : v ∈ S
    · have hUS : U ⊆ S := fun u hu => by
        have h := he u v (mem_filter.mp hu).2.le
        by_contra hn
        simp [hv, hn] at h
      rw [inter_eq_left.mpr hUS] at hidle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hSk ▸ card_le_card hUS)
      have := Nat.mul_le_mul_left k (Nat.le_mul_self d)
      subst hd
      nlinarith
    · have hSU : S ⊆ U := fun u hu => by
        refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun hle => ?_⟩
        have h := he v u hle
        simp [hv, hu] at h
      rw [inter_eq_right.mpr hSU, hSk] at hidle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hSk ▸ card_le_card hSU)
      have := Nat.mul_le_mul_left k (Nat.le_mul_self d)
      rw [hd] at hcount hidle
      nlinarith

end Gadget

/-! ### The instance -/

section Instance

variable {n k : ℕ} {es : List (ℕ × ℕ)}

-- The number of left vertices. They come first in the new instance, block after block.
private def side (n k : ℕ) : ℕ := (n + 1) * twins k

private def size (n k : ℕ) : ℕ := side n k + (n + 1) * (n + 1) * (k + 1)

-- Whether the block `x` is joined to the right vertex of number `t`.
private def cross (n k : ℕ) (es : List (ℕ × ℕ)) (x t : ℕ) : Bool :=
  let u := t / (k + 1) / (n + 1)
  let v := t / (k + 1) % (n + 1)
  decide (x = u) || (decide (x = v) ||
    (decide (t % (k + 1) = k) && (decide (u < v) && !decide ((u, v) ∈ es))))

-- Whether the vertices `a < b` are joined.
private def linked (n k : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a < b) && (decide (b < side n k) ||
    (!decide (a < side n k) || cross n k es (a / twins k) (b - side n k)))

private def target (n k : ℕ) (es : List (ℕ × ℕ)) : TreewidthInstance :=
  (size n k, (List.range (size n k) ×ˢ List.range (size n k)).filter
    fun e => linked n k es e.1 e.2, bound n k)

private theorem linked_lt {a b : ℕ} (h : linked n k es a b = true) : a < b :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem adj_target {a b : Fin (size n k)} :
    (Graph (target n k es)).Adj a b ↔ linked n k es a b = true ∨ linked n k es b a = true := by
  have h (a b : Fin (size n k)) : (a.val, b.val) ∈ (target n k es).2.1 ↔
      linked n k es a b = true := by
    simp [target]
  change a ≠ b ∧ ((a.val, b.val) ∈ (target n k es).2.1 ∨ (b.val, a.val) ∈ (target n k es).2.1) ↔ _
  rw [h, h]
  refine and_iff_right_of_imp fun h => ?_
  rintro rfl
  exact h.elim (fun h => (linked_lt h).ne rfl) fun h => (linked_lt h).ne rfl

private theorem wellFormed_target : CoBipartiteWellFormed (target n k es) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, fun (a, b) he => ?_⟩, ?_⟩
  · simp only [target, List.mem_filter, List.mem_product, List.mem_range] at he ⊢
    have h := linked_lt he.2
    exact ⟨he.1.1, he.1.2, h.ne, fun hr => (linked_lt hr.2).not_gt h⟩
  · refine ⟨Coloring.mk (fun a : Fin (size n k) => if a.val < side n k then (0 : Fin 2) else 1) ?_⟩
    intro a b hab hc
    obtain ⟨hne, hn⟩ := (compl_adj _ _ _).mp hab
    refine hn (adj_target.mpr ?_)
    have h : a.val < side n k ↔ b.val < side n k := by
      by_cases ha : a.val < side n k <;> by_cases hb : b.val < side n k <;> simp [ha, hb] at hc ⊢
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact .inl (by by_cases ha : a.val < side n k <;> simp_all [linked])
    · exact .inr (by by_cases ha : a.val < side n k <;> simp_all [linked])

-- The numbers of the left and right vertices in the new instance.
private def code (n k : ℕ) :
    (Fin (n + 1) × Fin (twins k)) ⊕ ((Fin (n + 1) × Fin (n + 1)) × Fin (k + 1)) ≃
      Fin (size n k) :=
  (finProdFinEquiv.sumCongr
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

private theorem code_inl (x : Fin (n + 1)) (r : Fin (twins k)) :
    (code n k (.inl (x, r))).val = r + twins k * x := rfl

private theorem code_inr (u v : Fin (n + 1)) (c : Fin (k + 1)) :
    (code n k (.inr ((u, v), c))).val = side n k + (c + (k + 1) * (v + (n + 1) * u)) := rfl

-- The pairs that a clique may not contain, listed from the lower to the higher vertex.
private def nonEdge (es : List (ℕ × ℕ)) (u v : Fin (n + 1)) : Prop :=
  u < v ∧ (u.val, v.val) ∉ es

private theorem cross_code (x u v : Fin (n + 1)) (c : Fin (k + 1)) :
    cross n k es x (c + (k + 1) * (v + (n + 1) * u)) = true ↔ touch (nonEdge es) x ((u, v), c) := by
  have h₁ : (c.val + (k + 1) * (v.val + (n + 1) * u.val)) / (k + 1) = v.val + (n + 1) * u.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt c.isLt, zero_add]
  have h₂ : (v.val + (n + 1) * u.val) / (n + 1) = u.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt v.isLt, zero_add]
  simp only [cross, touch, nonEdge, h₁, h₂, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt,
    Nat.mod_eq_of_lt v.isLt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Fin.ext_iff, Fin.val_last, Fin.lt_def]

private theorem adj_code (p q : (Fin (n + 1) × Fin (twins k)) ⊕
    ((Fin (n + 1) × Fin (n + 1)) × Fin (k + 1))) :
    (Graph (target n k es)).Adj (code n k p) (code n k q) ↔
      (blockGraph (touch (nonEdge es))).Adj p q := by
  have hl (a : Fin (n + 1) × Fin (twins k)) : (code n k (.inl a)).val < side n k :=
    (finProdFinEquiv a).isLt
  have hr (b : (Fin (n + 1) × Fin (n + 1)) × Fin (k + 1)) :
      ¬(code n k (.inr b)).val < side n k := not_lt.mpr (Nat.le_add_right _ _)
  have same (p q) (h : (code n k p).val < side n k ↔ (code n k q).val < side n k) :
      linked n k es (code n k p) (code n k q) = true ↔ code n k p < code n k q := by
    rw [Fin.lt_def]
    by_cases hq : (code n k q).val < side n k <;> simp only [linked, h, hq, decide_true,
      decide_false, Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_true, decide_eq_true_eq]
  have mixed (a b) : linked n k es (code n k (.inl a)) (code n k (.inr b)) = true ↔
      touch (nonEdge es) a.1 b := by
    have hlt := (hl a).trans_le (not_lt.mp (hr b))
    obtain ⟨x, r⟩ := a
    obtain ⟨⟨u, v⟩, c⟩ := b
    have hx : (code n k (.inl (x, r))).val / twins k = x := by
      rw [code_inl, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt r.isLt), Nat.div_eq_of_lt r.isLt,
        zero_add]
    have ht : (code n k (.inr ((u, v), c))).val - side n k =
        c + (k + 1) * (v + (n + 1) * u) := by rw [code_inr, Nat.add_sub_cancel_left]
    rw [linked, hx, ht]
    simp only [hlt, hl, hr, decide_true, decide_false, Bool.true_and, Bool.false_or, Bool.not_true]
    exact cross_code x u v c
  have back (a b) : linked n k es (code n k (.inr b)) (code n k (.inl a)) = false :=
    Bool.eq_false_iff.mpr fun h => (linked_lt h).not_gt ((hl a).trans_le (not_lt.mp (hr b)))
  rw [adj_target]
  rcases p with a | b <;> rcases q with a' | b'
  · rw [same _ _ (by simp [hl]), same _ _ (by simp [hl]), lt_or_lt_iff_ne,
      (code n k).injective.ne_iff]
    exact Sum.inl_injective.ne_iff
  · rw [mixed, back]
    exact or_iff_left (by simp)
  · rw [mixed, back]
    exact or_iff_right (by simp)
  · rw [same _ _ (by simp [hr]), same _ _ (by simp [hr]), lt_or_lt_iff_ne,
      (code n k).injective.ne_iff]
    exact Sum.inr_injective.ne_iff

private theorem treewidthAtMost_of_iso {V V' : Type} [Finite V] [Finite V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} {K : ℕ} (e : G ≃g G') (h : TreewidthAtMost G K) :
    TreewidthAtMost G' K := by
  obtain ⟨N, T, β, ⟨hT, hv, he, hc⟩, hw⟩ := h
  have hm (v : V') (x : Fin N) : v ∈ (β x).map e.toEmbedding.toEmbedding ↔ e.symm v ∈ β x :=
    ⟨fun h => by obtain ⟨w, hw, rfl⟩ := mem_map.mp h; simpa using hw,
      fun h => mem_map.mpr ⟨_, h, by simp⟩⟩
  refine ⟨N, T, fun x => (β x).map e.toEmbedding.toEmbedding, ⟨hT, fun v => ?_, fun u v huv => ?_,
    fun v => ?_⟩, fun x => by simpa using hw x⟩
  · simpa only [hm] using hv (e.symm v)
  · simpa only [hm] using he _ _ (e.symm.map_adj_iff.mpr huv)
  · rw [show {x | v ∈ (β x).map e.toEmbedding.toEmbedding} = {x | e.symm v ∈ β x} from
      Set.ext (hm v)]
    exact hc (e.symm v)

private theorem feasible_target (hk : k ≤ n) : TreewidthFeasible (target n k es) ↔
    ∃ S : Finset (Fin (n + 1)), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → (u.val, v.val) ∈ es := by
  let e : blockGraph (touch (k := k) (nonEdge es)) ≃g Graph (target n k es) :=
    ⟨code n k, fun {p q} => adj_code p q⟩
  have h : TreewidthFeasible (target n k es) ↔
      TreewidthAtMost (blockGraph (W := Fin (twins k)) (touch (k := k) (nonEdge (n := n) es)))
        (bound n k) :=
    ⟨treewidthAtMost_of_iso e.symm, treewidthAtMost_of_iso e⟩
  rw [h, treewidth_gadget hk]
  simp only [nonEdge, not_and, not_not]

end Instance

/-! ### The instance in polynomial time -/

section PolyTime

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

variable {α : Type} [MetaMathlibExt.BitstringEncoding α] {N k : α → ℕ} {E : α → List (ℕ × ℕ)}

private theorem polyMem {u v : α → ℕ} (hE : PolyRaw E) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => decide ((u a, v a) ∈ E a)) := by
  have hq : PolyRaw (fun p : α × (ℕ × ℕ) =>
      if decide (p.2.1 = u p.1) && decide (p.2.2 = v p.1) then [p.2.1] else []) :=
    .ite (.boolOp and ((PolyRaw.snd_fst.pair (PolyRaw.fst.comp hu)).comp .natEq)
      ((PolyRaw.snd_snd.pair (PolyRaw.fst.comp hv)).comp .natEq)) (.singleton .snd_fst) .nil
  have h := PolyRaw.listFlatMap (f := fun a (e : ℕ × ℕ) =>
    if decide (e.1 = u a) && decide (e.2 = v a) then [e.1] else []) hE hq
  refine (((PolyRaw.const 0).pair (h.comp .length)).comp .natLt).congr fun a => ?_
  rw [decide_eq_decide, List.length_pos_iff_exists_mem]
  simp [List.mem_flatMap]

private theorem polyCross {x t : α → ℕ} (hN : PolyRaw N) (hk : PolyRaw k) (hE : PolyRaw E)
    (hx : PolyRaw x) (ht : PolyRaw t) : PolyRaw (fun a => cross (N a) (k a) (E a) (x a) (t a)) := by
  have hs := ht.natDiv (hk.comp .succ)
  have hu := hs.natDiv (hN.comp .succ)
  have hv := (hs.pair (hN.comp .succ)).comp BinaryNatArith.natMod_raw
  have hc := (ht.pair (hk.comp .succ)).comp BinaryNatArith.natMod_raw
  exact .boolOp or ((hx.pair hu).comp .natEq) (.boolOp or ((hx.pair hv).comp .natEq)
    (.boolOp and ((hc.pair hk).comp .natEq) (.boolOp (fun b c => b && !c)
      ((hu.pair hv).comp .natLt) (polyMem hE hu hv))))

private theorem polyTwins (hk : PolyRaw k) : PolyRaw (fun a => twins (k a)) :=
  hk.natMul (((PolyRaw.const 2).natMul hk).comp .succ)

private theorem polySide (hN : PolyRaw N) (hk : PolyRaw k) :
    PolyRaw (fun a => side (N a) (k a)) := (hN.comp .succ).natMul (polyTwins hk)

private theorem polyLinked {u v : α → ℕ} (hN : PolyRaw N) (hk : PolyRaw k) (hE : PolyRaw E)
    (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => linked (N a) (k a) (E a) (u a) (v a)) := by
  have hs := polySide hN hk
  exact .boolOp and ((hu.pair hv).comp .natLt) (.boolOp or ((hv.pair hs).comp .natLt)
    (.boolOp (fun b c => !b || c) ((hu.pair hs).comp .natLt)
      (polyCross hN hk hE (hu.natDiv (polyTwins hk)) (hv.natSub hs))))

private theorem polyTarget (hN : PolyRaw N) (hk : PolyRaw k) (hE : PolyRaw E) (r : Polynomial ℕ)
    (hr : ∀ a, size (N a) (k a) ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => target (N a) (k a) (E a)) := by
  have hsq := (hN.comp .succ).natMul (hN.comp .succ)
  have hs : PolyRaw (fun a => size (N a) (k a)) :=
    (polySide hN hk).natAdd (hsq.natMul (hk.comp .succ))
  have hrange := PolyRaw.range hs r hr
  have hpairs : PolyRaw (fun a => (List.range (size (N a) (k a))).flatMap fun u =>
      (List.range (size (N a) (k a))).map fun v => (u, v)) :=
    PolyRaw.listFlatMap (f := fun a u => (List.range (size (N a) (k a))).map fun v => (u, v)) hrange
      (PolyRaw.listMap (h := fun p : α × ℕ => List.range (size (N p.1) (k p.1)))
        (f := fun p v => (p.2, v)) (PolyRaw.fst.comp hrange) ((PolyRaw.fst.comp .snd).pair .snd))
  have hl : PolyRaw (fun p : α × (ℕ × ℕ) =>
      if linked (N p.1) (k p.1) (E p.1) p.2.1 p.2.2 then [p.2] else []) :=
    .ite (polyLinked (PolyRaw.fst.comp hN) (PolyRaw.fst.comp hk) (PolyRaw.fst.comp hE) .snd_fst
      .snd_snd) (.singleton .snd) .nil
  have hfilter (l : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) :
      (l.flatMap fun e => if p e then [e] else []) = l.filter p := by
    induction l with
    | nil => rfl
    | cons e l ih => cases h : p e <;> simp [h, ih]
  have hedges : PolyRaw (fun a => (target (N a) (k a) (E a)).2.1) := by
    have h := PolyRaw.listFlatMap (f := fun a (e : ℕ × ℕ) =>
      if linked (N a) (k a) (E a) e.1 e.2 then [e] else []) hpairs hl
    exact h.congr fun a => hfilter _ _
  have hb : PolyRaw (fun a => bound (N a) (k a)) := ((hk.comp .succ).natMul
    ((hsq.natAdd (hk.natMul hk)).natAdd hk)).natSub (.const 1)
  exact hs.pair (hedges.pair hb)

end PolyTime

/-! ### The reduction from CLIQUE -/

section Reduction

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

-- The vertex count, the edge list, the clique size, and a last entry that is not used. A malformed
-- input is read as the graph without vertices and the clique size one.
private def parse (x : List Bool) : ℕ × List (ℕ × ℕ) × ℕ × ℕ :=
  (bitDecode (cliqueToDensest x)).elim (0, [], 1, 0) id

-- The cap changes nothing, because CLIQUE instances write the vertex count in unary. It makes the
-- polynomial bound on the new instance evident.
private def order (x : List Bool) : ℕ := min (parse x).1 x.length

-- The cap only matters where `build` rejects.
private def goal (x : List Bool) : ℕ := min (parse x).2.2.1 (order x)

private def reject : TreewidthInstance := (1, [(0, 0)], 0)

private def build (x : List Bool) : TreewidthInstance :=
  if order x < (parse x).2.2.1 then reject else target (order x) (goal x) (parse x).2.1

private theorem polyBuild : PolyRaw build := by
  have hp : PolyRaw parse := by
    have hn := polyCanonical_nat
    have dn := polyDecodable_nat
    exact .of_bits (isPolyTime_cliqueToDensest.comp (PolyRaw.decodeElim
      (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn))
        (polyCanonical_prod hn hn)))
      (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
        (polyDecodable_prod dn dn))) PolyRaw.id (0, [], 1, 0)))
  have hmin {f g : List Bool → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun x => min (f x) (g x)) :=
    (hf.natSub (hf.natSub hg)).congr fun _ => Nat.sub_sub_eq_min _ _
  have hk := (hp.comp .snd_snd).comp .fst
  have hN : PolyRaw order := hmin (hp.comp .fst) .length
  have hg : PolyRaw goal := hmin hk hN
  have ht := polyTarget hN hg (hp.comp .snd_fst)
    ((.X + 1) * (.X * (2 * .X + 1)) + (.X + 1) * (.X + 1) * (.X + 1)) fun x => by
      have h₁ : order x ≤ (bitEncode x).length :=
        (min_le_right _ _).trans (PolyRaw.length_le_encode_list x)
      have h₂ : goal x ≤ (bitEncode x).length := (min_le_right _ _).trans h₁
      simp only [size, side, twins, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      gcongr
  exact (PolyRaw.ite ((hN.pair hk).comp .natLt) (.const reject) ht).congr fun x => by
    simp [build]

private theorem exists_clique_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ S : Finset (Fin (n + 1)), S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → (u.val, v.val) ∈ edgesOfBits n bits) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [exists_natClique_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    by_cases hl : Fin.last n ∈ S
    · -- The added vertex is isolated, so `S` has no other vertex.
      have hs : S = {Fin.last n} := eq_singleton_iff_unique_mem.mpr ⟨hl, fun u hu => by
        by_contra hne
        exact (edge_increasing (h u hu _ hl (Fin.lt_last_iff_ne_last.mpr hne))).2.ne rfl⟩
      rw [hs, card_singleton] at hS
      exact ⟨{0}, by simp; omega, hS, by simp⟩
    · have hlt (u) (hu : u ∈ S) : u.val < n := Fin.val_lt_last fun h => hl (h ▸ hu)
      refine ⟨S.map Fin.valEmbedding, by simpa using hlt, by simpa using hS, ?_⟩
      simp only [mem_map, Fin.valEmbedding_apply, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact fun u hu v hv huv => (mem_edges hb huv (hlt v hv)).mp (h u hu v hv huv)
  · rintro ⟨S, hlt, hS, h⟩
    refine ⟨S.attachFin fun v hv => (hlt v hv).trans n.lt_succ_self, by simpa using hS, ?_⟩
    simp only [mem_attachFin]
    exact fun u hu v hv huv => (mem_edges hb huv (hlt _ hv)).mpr (h _ hu _ hv huv)

private theorem build_correct (x : List Bool) :
    cliqueDec x = treewidthCoBipartiteDec (bitEncode (build x)) := by
  have hdec (i : TreewidthInstance) : treewidthCoBipartiteDec (bitEncode i) = true ↔
      CoBipartiteWellFormed i ∧ TreewidthFeasible i := by
    simp [treewidthCoBipartiteDec]
  have hreject : treewidthCoBipartiteDec (bitEncode reject) = false :=
    Bool.eq_false_iff.mpr fun h => (((hdec _).mp h).1.1.2 (0, 0) (by simp [reject])).2.2.1 rfl
  have hbad (h : cliqueToDensest x = []) : build x = reject := by
    have hp : parse x = (0, [], 1, 0) := by rw [parse, h]; rfl
    simp [build, order, hp]
  cases hx : decodeKG x with
  | none =>
    rw [hbad (by rw [cliqueToDensest, hx]), hreject]
    exact kgDec_of_decodeKG_eq_none hx
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hclique : cliqueDec x = true ↔ bits.length = (pairs n).length ∧
        ∃ s, (toGraph n bits).IsNClique k s := by
      rw [decodeKG_eq_some_iff.mp hx]
      exact kgDec_encodeKG_eq_true
    rw [Bool.eq_iff_iff, hclique]
    by_cases hb : bits.length = (pairs n).length
    · have hp : parse x = (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [parse, cliqueToDensest, hx, hb, bitDecode_bitEncode]
      have ho : order x = n := by
        rw [order, hp, decodeKG_eq_some_iff.mp hx]
        simp [encodeKG]
        omega
      by_cases hk : n < k
      · rw [build, ho, hp, ite_eq_left hk, hreject]
        simp only [hb, true_and, Bool.false_eq_true, iff_false, not_exists]
        exact fun s hs => hk.not_ge (by simpa [hs.card_eq] using s.card_le_univ)
      · have hg : goal x = k := by rw [goal, ho, hp]; exact min_eq_left (not_lt.mp hk)
        rw [build, ho, hp, ite_eq_right hk, hg, hdec, and_iff_right wellFormed_target,
          feasible_target (not_lt.mp hk), exists_clique_iff hb (not_lt.mp hk), and_iff_right hb]
    · rw [hbad (by simp [cliqueToDensest, hx, hb]), hreject]
      simp [hb]

end Reduction

/-- **SAT reduces to TREEWIDTH OF CO-BIPARTITE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Arnborg, Corneil and Proskurowski (1987); Bodlaender et al.
(2025), Corollary 3.2. -/
public theorem satDec_polyManyOneRed_treewidthCoBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthCoBipartiteDec :=
  Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    ⟨fun x => MetaMathlibExt.BitstringEncoding.bitEncode (build x),
      polyBuild.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      build_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
