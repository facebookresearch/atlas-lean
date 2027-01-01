/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ZigZagTrails
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for rooted binary phylogenetic networks and their zig-zag trails

A rooted binary phylogenetic network on three leaves with one reticulation vertex, its arcs and
their maximal zig-zag trails, and the families of Hayamizu's equation (1) for small `m`:

* the network has the root `0`, the tree vertices `1` and `2`, the reticulation vertex `3` (with
  parents `1` and `2`) and the leaves `4`, `5` and `6`; its arcs are `0 → 1`, `0 → 2`, `1 → 3`,
  `1 → 4`, `2 → 3`, `2 → 6`, `3 → 5`;
* its maximal zig-zag trails are the M-fence `2 < 0 > 1` of the two arcs leaving the root, the
  M-fence `4 < 1 > 3 < 2 > 6` of four arcs, and the N-fence of the single arc `3 → 5`;
* the numbers `α(Z)` of the two M-fences are `1` and `2`;
* the family of an M-fence with `6` arcs has the three sets `⟨1(01)^2 1⟩`, `⟨1(01)(10)1⟩` and
  `⟨1(10)^2 1⟩` of Hayamizu's Figure 5;
* dropping the arc `2 → 3` leaves a spanning tree that subdivides a rooted binary phylogenetic
  tree on the leaves `4`, `5`, `6`, so the network is tree-based.
-/

open Domains.Biology.Phylogenetics.TreeBasedNetworks

namespace DomainsTest.Biology.Phylogenetics.ZigZagTrails

/-- The arcs of the example network. -/
def arcs : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 6), (3, 5)}

/-- The digraph of the example network. -/
def G : Digraph (Fin 7) where
  Adj u v := (u, v) ∈ arcs

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable ((u, v) ∈ arcs))

theorem adj_lt : ∀ u v : Fin 7, G.Adj u v → u < v := by decide

theorem isAcyclic : G.IsAcyclic := by
  intro v hv
  have key : ∀ {u w : Fin 7}, Relation.TransGen G.Adj u w → u < w := by
    intro u w h
    induction h with
    | single h => exact adj_lt _ _ h
    | tail _ h ih => exact ih.trans (adj_lt _ _ h)
  exact lt_irrefl _ (key hv)

theorem degrees : ∀ v : Fin 7, v ≠ 0 → ¬ (∃ i : Fin 3, ![4, 5, 6] i = v) →
    ((Finset.univ.filter fun u => G.Adj u v).card = 1 ∧
        (Finset.univ.filter fun w => G.Adj v w).card = 2) ∨
      ((Finset.univ.filter fun u => G.Adj u v).card = 2 ∧
        (Finset.univ.filter fun w => G.Adj v w).card = 1) := by
  decide

theorem leaves : ∀ v : Fin 7, (∃ i : Fin 3, ![4, 5, 6] i = v) ↔
    ((Finset.univ.filter fun u => G.Adj u v).card = 1 ∧
      (Finset.univ.filter fun w => G.Adj v w).card = 0) := by
  decide

/-- The example network: a rooted binary phylogenetic network on `Fin 3`. -/
def N₀ : RootedBinaryPhyloNetwork (Fin 3) (Fin 7) where
  graph := G
  acyclic := isAcyclic
  root := 0
  leaf := ![4, 5, 6]
  leaf_injective := by decide
  inDeg_root := by
    rw [inDeg_eq_card]
    decide
  outDeg_root := by
    rw [outDeg_eq_card]
    decide
  mem_range_leaf := by
    intro v
    rw [Set.mem_range, inDeg_eq_card, outDeg_eq_card]
    exact leaves v
  degree_cases := by
    intro v h0 hl
    rw [inDeg_eq_card, outDeg_eq_card]
    exact degrees v h0 fun ⟨i, hi⟩ => hl ⟨i, hi⟩

instance : DecidableEq N₀.Arc := fun a b =>
  decidable_of_iff (a.tail = b.tail ∧ a.head = b.head)
    ⟨fun h => RootedBinaryPhyloNetwork.Arc.ext' N₀ h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance : Fintype N₀.Arc :=
  Fintype.ofEquiv {p : Fin 7 × Fin 7 // (p.1, p.2) ∈ arcs}
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun a => ⟨(a.tail, a.head), a.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : DecidableRel N₀.ShareEnd := fun a b =>
  inferInstanceAs (Decidable (a.head = b.head ∨ a.tail = b.tail))

/-- The arc `u → v` of the example network. -/
def arc (u v : Fin 7) (h : G.Adj u v := by decide) : N₀.Arc :=
  ⟨u, v, h⟩

/-- The two arcs leaving the root, listed as `2 < 0 > 1`. -/
def l₁ : List N₀.Arc := [arc 0 2, arc 0 1]

/-- The four arcs `4 < 1 > 3 < 2 > 6`. -/
def l₂ : List N₀.Arc := [arc 1 4, arc 1 3, arc 2 3, arc 2 6]

/-- The single arc `3 → 5`. -/
def l₃ : List N₀.Arc := [arc 3 5]

theorem isOrderedTrail₁ : N₀.IsOrderedTrail l₁ := ⟨by simp [l₁], by decide, by decide⟩

theorem isOrderedTrail₂ : N₀.IsOrderedTrail l₂ := ⟨by simp [l₂], by decide, by decide⟩

theorem isOrderedTrail₃ : N₀.IsOrderedTrail l₃ := ⟨by simp [l₃], by decide, by decide⟩

theorem closed₁ : ∀ a ∈ l₁, ∀ b : N₀.Arc, N₀.ShareEnd b a → b ∈ l₁ := by decide

theorem closed₂ : ∀ a ∈ l₂, ∀ b : N₀.Arc, N₀.ShareEnd b a → b ∈ l₂ := by decide

theorem closed₃ : ∀ a ∈ l₃, ∀ b : N₀.Arc, N₀.ShareEnd b a → b ∈ l₃ := by decide

/-- The arcs of the example network are partitioned into the three maximal zig-zag trails
listed by `l₁`, `l₂` and `l₃`. -/
theorem isTrailDecomposition₀ :
    N₀.IsTrailDecomposition {{a | a ∈ l₁}, {a | a ∈ l₂}, {a | a ∈ l₃}} := by
  refine ⟨?_, fun a => ?_⟩
  · intro Z hZ
    rcases hZ with rfl | rfl | rfl
    · exact N₀.isMaximalZigZagTrail_of_closed ⟨l₁, isOrderedTrail₁, rfl⟩ closed₁
    · exact N₀.isMaximalZigZagTrail_of_closed ⟨l₂, isOrderedTrail₂, rfl⟩ closed₂
    · exact N₀.isMaximalZigZagTrail_of_closed ⟨l₃, isOrderedTrail₃, rfl⟩ closed₃
  · have hcov : ∀ a : N₀.Arc, a ∈ l₁ ∨ a ∈ l₂ ∨ a ∈ l₃ := by decide
    have hdisj : ∀ a : N₀.Arc,
        (a ∈ l₁ → a ∉ l₂ ∧ a ∉ l₃) ∧ (a ∈ l₂ → a ∉ l₁ ∧ a ∉ l₃) ∧ (a ∈ l₃ → a ∉ l₁ ∧ a ∉ l₂) := by
      decide
    rcases hcov a with h | h | h
    · refine ⟨_, ⟨Or.inl rfl, h⟩, ?_⟩
      rintro Z ⟨hZ | hZ | hZ, haZ⟩ <;> subst hZ
      · rfl
      · exact absurd haZ (((hdisj a).1 h).1)
      · exact absurd haZ (((hdisj a).1 h).2)
    · refine ⟨_, ⟨Or.inr (Or.inl rfl), h⟩, ?_⟩
      rintro Z ⟨hZ | hZ | hZ, haZ⟩ <;> subst hZ
      · exact absurd haZ (((hdisj a).2.1 h).1)
      · rfl
      · exact absurd haZ (((hdisj a).2.1 h).2)
    · refine ⟨_, ⟨Or.inr (Or.inr rfl), h⟩, ?_⟩
      rintro Z ⟨hZ | hZ | hZ, haZ⟩ <;> subst hZ
      · exact absurd haZ (((hdisj a).2.2 h).1)
      · exact absurd haZ (((hdisj a).2.2 h).2)
      · rfl

/-- The single arc `3 → 5` is an N-fence: it is not a crown, having fewer than four arcs. -/
example : N₀.IsNFence {a | a ∈ l₃} := by
  have hn : ({a | a ∈ l₃} : Set N₀.Arc).ncard = 1 := by
    rw [N₀.ncard_eq_length (by decide)]
    rfl
  have hmax : N₀.IsMaximalZigZagTrail {a | a ∈ l₃} :=
    N₀.isMaximalZigZagTrail_of_closed ⟨l₃, isOrderedTrail₃, rfl⟩ closed₃
  refine ⟨hmax, fun h => ?_, by rw [hn]; exact odd_one⟩
  have := h.four_le_ncard
  omega

/-- The two arcs leaving the root are an M-fence `2 < 0 > 1`: not a crown, an even number of arcs,
and the first two arcs share their tail. -/
theorem isMFence₁ : N₀.IsMFence {a | a ∈ l₁} := by
  have hn : ({a | a ∈ l₁} : Set N₀.Arc).ncard = 2 := by
    rw [N₀.ncard_eq_length (by decide)]
    rfl
  have hmax : N₀.IsMaximalZigZagTrail {a | a ∈ l₁} :=
    N₀.isMaximalZigZagTrail_of_closed ⟨l₁, isOrderedTrail₁, rfl⟩ closed₁
  refine ⟨hmax, fun h => ?_, by rw [hn]; exact even_two, l₁, arc 0 2, arc 0 1, [],
    isOrderedTrail₁, rfl, rfl, rfl⟩
  have := h.four_le_ncard
  omega

theorem ncard₂ : ({a | a ∈ l₂} : Set N₀.Arc).ncard = 4 := by
  rw [N₀.ncard_eq_length (by decide)]
  rfl

/-- No listing of the four arcs of `l₂` closes up, since the first and last arcs of a listing
share no end: the four arcs are not a crown. -/
theorem not_isCrown₂ : ¬ N₀.IsCrown {a | a ∈ l₂} := by
  have hall : ∀ x1 ∈ l₂, ∀ x2 ∈ l₂, ∀ x3 ∈ l₂, ∀ x4 ∈ l₂, [x1, x2, x3, x4].Nodup →
      [x1, x2, x3, x4].IsChain N₀.ShareEnd → ¬ N₀.ShareEnd x4 x1 := by
    decide
  rintro ⟨-, l, hl, hlZ, -, -, a, b, ha, hb, hab⟩
  have hlen : l.length = 4 := by
    rw [← N₀.ncard_eq_length hl.2.1, hlZ]
    exact ncard₂
  have hmem : ∀ x, x ∈ l → x ∈ l₂ := fun x hx => by
    have : x ∈ ({a | a ∈ l} : Set N₀.Arc) := hx
    rw [hlZ] at this
    exact this
  rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, t⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
    List.getLast?_singleton] at ha hb
  subst ha
  subst hb
  exact hall _ (hmem _ (by simp)) _ (hmem _ (by simp)) _ (hmem _ (by simp)) _ (hmem _ (by simp))
    hl.2.1 hl.2.2 hab

/-- The four arcs `4 < 1 > 3 < 2 > 6` are an M-fence. -/
theorem isMFence₂ : N₀.IsMFence {a | a ∈ l₂} := by
  exact ⟨N₀.isMaximalZigZagTrail_of_closed ⟨l₂, isOrderedTrail₂, rfl⟩ closed₂, not_isCrown₂,
    by rw [ncard₂]; decide, l₂, arc 1 4, arc 1 3, [arc 2 3, arc 2 6], isOrderedTrail₂, rfl, rfl,
    rfl⟩

/-- The two arcs leaving the root are not also a W-fence. -/
example : ¬ (N₀.IsMFence {a | a ∈ l₁} ∧ N₀.IsWFence {a | a ∈ l₁}) :=
  N₀.not_isMFence_and_isWFence _

/-- The root is the only vertex of in-degree `0`. -/
example (v : Fin 7) (h : inDeg N₀.graph v = 0) : v = 0 :=
  N₀.eq_root_of_inDeg_eq_zero h

/-- The `0`–`1` words of the paper's equation (1) for `m = 6` (Figure 5 gives the three of an
M-fence): `⟨1(01)^2 1⟩ = 101011`, `⟨1(01)(10)1⟩ = 101101` and `⟨1(10)^2 1⟩ = 110101`, with the
positions of the `1`s counted from `0`. -/
example : mFencePatterns 6 = {{0, 2, 4, 5}, {0, 2, 3, 5}, {0, 1, 3, 5}} := by decide

/-- The words `⟨1(01)1⟩ = 1011` and `⟨1(10)1⟩ = 1101` of an M-fence with `4` arcs. -/
example : mFencePatterns 4 = {{0, 2, 3}, {0, 1, 3}} := by decide

/-- The two words `⟨(10)^2⟩ = 1010` and `⟨(01)^2⟩ = 0101` of a crown with `4` arcs. -/
example : crownPatterns 4 = {{0, 2}, {1, 3}} := by decide

/-- The word `⟨1(01)^2⟩ = 10101` of an N-fence with `5` arcs. -/
example : nFencePatterns 5 = {{0, 2, 4}} := by decide

example : (mFencePatterns 6).card = 3 := card_mFencePatterns 6



/-! ### A subdivision of a rooted binary phylogenetic tree inside the example network

Dropping the arc `2 → 3` from the example network leaves the arcs `0 → 1`, `0 → 2`, `1 → 3`,
`1 → 4`, `2 → 6`, `3 → 5`, a subdivision of the tree with root `0`, tree vertex `1` and leaves
`4`, `5` and `6`: the arc to the leaf `6` is subdivided by the vertex `2` and the arc to the leaf
`5` by the vertex `3`. -/

/-- The base tree: the root `0`, the tree vertex `1` and the leaves `2`, `3`, `4`. -/
def GB : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ ({(0, 1), (0, 4), (1, 2), (1, 3)} : Finset (Fin 5 × Fin 5))

instance : DecidableRel GB.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ ({(0, 1), (0, 4), (1, 2), (1, 3)} : Finset (Fin 5 × Fin 5))))

theorem adj_lt_GB : ∀ u v : Fin 5, GB.Adj u v → u < v := by decide

theorem isAcyclicGB : GB.IsAcyclic := by
  intro v hv
  have key : ∀ {u w : Fin 5}, Relation.TransGen GB.Adj u w → u < w := by
    intro u w h
    induction h with
    | single h => exact adj_lt_GB _ _ h
    | tail _ h ih => exact ih.trans (adj_lt_GB _ _ h)
  exact lt_irrefl _ (key hv)

/-- The base tree as a rooted binary phylogenetic network on `Fin 3`. -/
def B₀ : RootedBinaryPhyloNetwork (Fin 3) (Fin 5) where
  graph := GB
  acyclic := isAcyclicGB
  root := 0
  leaf := ![2, 3, 4]
  leaf_injective := by decide
  inDeg_root := by
    rw [inDeg_eq_card]
    decide
  outDeg_root := by
    rw [outDeg_eq_card]
    decide
  mem_range_leaf := by
    intro v
    rw [Set.mem_range, inDeg_eq_card, outDeg_eq_card]
    revert v
    decide
  degree_cases := by
    intro v h0 hl
    rw [inDeg_eq_card, outDeg_eq_card]
    have : ∀ v : Fin 5, v ≠ 0 → ¬ (∃ i : Fin 3, ![2, 3, 4] i = v) →
        ((Finset.univ.filter fun u => GB.Adj u v).card = 1 ∧
            (Finset.univ.filter fun w => GB.Adj v w).card = 2) ∨
          ((Finset.univ.filter fun u => GB.Adj u v).card = 2 ∧
            (Finset.univ.filter fun w => GB.Adj v w).card = 1) := by
      decide
    exact this v h0 fun ⟨i, hi⟩ => hl ⟨i, hi⟩

/-- The base tree is a rooted binary phylogenetic tree: it has no reticulation vertex. -/
theorem isPhyloTree_B₀ : B₀.IsPhyloTree := by
  intro v ⟨h0, hl, hnot⟩
  have key : ∀ v : Fin 5, v ≠ 0 → ¬ (∃ i : Fin 3, ![2, 3, 4] i = v) →
      (Finset.univ.filter fun u => GB.Adj u v).card = 1 ∧
        (Finset.univ.filter fun w => GB.Adj v w).card = 2 := by
    decide
  refine hnot ?_
  change inDeg GB v = 1 ∧ outDeg GB v = 2
  rw [inDeg_eq_card, outDeg_eq_card]
  exact key v h0 fun ⟨i, hi⟩ => hl ⟨i, hi⟩

/-- The embedding of the base tree's vertices in the example network. -/
def ι₀ : Fin 5 → Fin 7 := ![0, 1, 4, 5, 6]

/-- The vertices replacing each arc of the base tree: `2` on the arc to the leaf `4` of the base
tree (the leaf `6`), `3` on the arc to its leaf `3` (the leaf `5`). -/
def inner₀ (e : {p : Fin 5 × Fin 5 // GB.Adj p.1 p.2}) : List (Fin 7) :=
  if e.1 = (0, 4) then [2] else if e.1 = (1, 3) then [3] else []

/-- The arcs kept: all but `2 → 3`. -/
def keptArcs : List N₀.Arc :=
  [arc 0 1, arc 0 2, arc 1 3, arc 1 4, arc 2 6, arc 3 5]

/-- The pairs of the kept arcs. -/
def keptPairs : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (1, 3), (1, 4), (2, 6), (3, 5)}

theorem adj_keptArcs (x y : Fin 7) :
    (N₀.arcSubgraph {a | a ∈ keptArcs}).Adj x y ↔ (x, y) ∈ keptPairs := by
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩
    revert a
    decide
  · intro h
    have hG : G.Adj x y := by
      revert h
      revert x y
      decide
    have hback : ∀ a : N₀.Arc, (a.tail, a.head) ∈ keptPairs → a ∈ keptArcs := by
      decide
    exact ⟨⟨x, y, hG⟩, hback ⟨x, y, hG⟩ h, rfl, rfl⟩

theorem isSubdivisionVia₀ :
    IsSubdivisionVia GB (N₀.arcSubgraph {a | a ∈ keptArcs}) ι₀ := by
  have hadj := adj_keptArcs
  refine ⟨by decide, inner₀, by decide, ?_, by decide, ?_, ?_⟩
  · simp only [Set.mem_range]
    decide
  · simp only [Set.mem_range]
    decide
  · intro x y
    rw [hadj]
    revert x y
    decide

/-- The number `α(Z)` of the four-arc M-fence is `4 / 2 = 2`. -/
example : N₀.trailCount {a | a ∈ l₂} = 2 := by
  have hN : ¬ N₀.IsNFence {a | a ∈ l₂} := fun h =>
    (Nat.not_even_iff_odd.2 h.2.2) (by rw [ncard₂]; decide)
  simp only [RootedBinaryPhyloNetwork.trailCount, not_isCrown₂, hN, isMFence₂, ↓reduceIte, ncard₂]

/-- The number `α(Z)` of the two-arc M-fence is `2 / 2 = 1`. -/
example : N₀.trailCount {a | a ∈ l₁} = 1 := by
  have hn : ({a | a ∈ l₁} : Set N₀.Arc).ncard = 2 := by
    rw [N₀.ncard_eq_length (by decide)]
    rfl
  have hC : ¬ N₀.IsCrown {a | a ∈ l₁} := fun h => by
    have := h.four_le_ncard
    omega
  have hN : ¬ N₀.IsNFence {a | a ∈ l₁} := fun h =>
    (Nat.not_even_iff_odd.2 h.2.2) (by rw [hn]; decide)
  simp only [RootedBinaryPhyloNetwork.trailCount, hC, hN, isMFence₁, ↓reduceIte, hn]

/-- The base tree's leaves are matched with the example network's: `ι₀ (B₀.leaf x) = N₀.leaf x`. -/
theorem leaf_matches : ∀ x, ι₀ (B₀.leaf x) = N₀.leaf x := by decide

/-- The spanning subgraph with the arcs `keptArcs` is a subdivision of a rooted binary phylogenetic
tree whose leaves are those of the example network. -/
example : ∃ (W : Type) (_ : Finite W) (B : RootedBinaryPhyloNetwork (Fin 3) W) (ι : W → Fin 7),
    B.IsPhyloTree ∧ IsSubdivisionVia B.graph (N₀.arcSubgraph {a | a ∈ keptArcs}) ι ∧
      ∀ x, ι (B.leaf x) = N₀.leaf x :=
  ⟨Fin 5, inferInstance, B₀, ι₀, isPhyloTree_B₀, isSubdivisionVia₀, leaf_matches⟩

/-! ### The spanning subgraph with the kept arcs is a subdivision tree -/

/-- The underlying undirected graph of the spanning subgraph with the kept arcs. -/
def T₀ : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ keptPairs

instance : DecidableRel T₀.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ keptPairs ∨ (v, u) ∈ keptPairs)))

theorem fromRel_arcSubgraph :
    SimpleGraph.fromRel (N₀.arcSubgraph {a | a ∈ keptArcs}).Adj = T₀ := by
  ext x y
  simp only [SimpleGraph.fromRel_adj, adj_keptArcs, T₀]

theorem isTree_T₀ : T₀.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable T₀).2 ⟨0, fun w => ?_⟩, ?_⟩
  · have h01 : T₀.Adj 0 1 := by decide
    have h02 : T₀.Adj 0 2 := by decide
    have h13 : T₀.Adj 1 3 := by decide
    have h14 : T₀.Adj 1 4 := by decide
    have h26 : T₀.Adj 2 6 := by decide
    have h35 : T₀.Adj 3 5 := by decide
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h02.reachable
    · exact h01.reachable.trans h13.reachable
    · exact h01.reachable.trans h14.reachable
    · exact (h01.reachable.trans h13.reachable).trans h35.reachable
    · exact h02.reachable.trans h26.reachable
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    decide

/-- The spanning subgraph with the kept arcs is a subdivision tree of the example network. -/
theorem isSubdivisionTree₀ : N₀.IsSubdivisionTree {a | a ∈ keptArcs} :=
  ⟨by rw [fromRel_arcSubgraph]; exact isTree_T₀, Fin 5, inferInstance, B₀, ι₀, isPhyloTree_B₀,
    isSubdivisionVia₀, leaf_matches⟩

/-- The example network is tree-based. -/
example : N₀.IsTreeBased :=
  ⟨_, isSubdivisionTree₀⟩

end DomainsTest.Biology.Phylogenetics.ZigZagTrails
