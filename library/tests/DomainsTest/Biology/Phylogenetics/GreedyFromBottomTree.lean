/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GreedyFromBottomTree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for greedy-from-the-bottom trees, caterpillars and subtree-size products

Each tree below is given by the parent of every vertex other than the root `0`, and every parent
has a smaller label than its child.

* `bal4`, the fully balanced tree with four leaves (`0 → 1, 2`, `1 → 3, 4`, `2 → 5, 6`), is a GFB
  tree: two cherries are formed first, then joined.
* `cat4`, the caterpillar with four leaves, labelled as the caterpillar digraph (`0 → 1, 3`,
  `1 → 2, 4`, `2 → 5, 6`), is a caterpillar with clade sizes `4`, `3`, `2`, and it is not a GFB
  tree: its vertex `1` joins the cherry at `2` while the leaf `3` is still a tree of its own.
* `gfb5` (`0 → 1, 2`, `1 → 3, 4`, `3 → 5, 6`, `2 → 7, 8`) is a GFB tree with five leaves: two
  cherries, then the remaining leaf with one of them, then the last join.

The products `π_c` follow from the clade sizes: `(4 + c)(2 + c)²` for `bal4`,
`(4 + c)(3 + c)(2 + c)` for `cat4` and `(5 + c)(3 + c)(2 + c)²` for `gfb5`, so `bal4` and `cat4`
have different shapes, and `π_c(bal4) < π_c(cat4)` for `c > -2`.
-/

namespace DomainsTest.Biology.Phylogenetics.GreedyFromBottomTree

open WantedExt.Biology.CladeSizeMetaconceptWanted
open Domains.Biology.Phylogenetics.GreedyFromBottomTree

/-! ### Trees from parent lists -/

/-- The digraph on `Fin m` with an arc from `par v` to every vertex `v ≠ 0`. -/
private def parentGraph {m : ℕ} [NeZero m] (par : Fin m → Fin m) : Digraph (Fin m) where
  Adj u v := v ≠ 0 ∧ par v = u

private instance instDecidableRelParentGraph {m : ℕ} [NeZero m] (par : Fin m → Fin m) :
    DecidableRel (parentGraph par).Adj :=
  fun u v => inferInstanceAs (Decidable (v ≠ 0 ∧ par v = u))

-- A parent list whose parents precede their children is a rooted tree at `0`: `0` is reached
-- from itself, and every other vertex from its parent, by induction on the label.
private theorem parentGraph_isRootedTree {m : ℕ} [NeZero m] (par : Fin m → Fin m)
    (hpar : ∀ v, v ≠ 0 → par v < v) : (parentGraph par).IsRootedTree 0 := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨fun u h => h.1 rfl, fun v hv => ⟨par v, ⟨hv, rfl⟩, fun u hu => hu.2.symm⟩, ?_⟩
  suffices h : ∀ k, ∀ v : Fin m, (v : ℕ) = k → Relation.ReflTransGen (parentGraph par).Adj 0 v from
    fun v => h v v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]
    · have hlt : ((par v : Fin m) : ℕ) < k := by
        rw [← hv]
        exact hpar v h0
      exact (ih _ hlt (par v) rfl).tail ⟨h0, rfl⟩

-- Children and leaves as decidable filters, whatever the instances used.
private theorem children_eq {m : ℕ} (G : Digraph (Fin m)) [DecidableRel G.Adj] (v : Fin m) :
    children G v = Finset.univ.filter (G.Adj v) := by
  ext w
  simp [children]

-- The leaves of a tree from a parent list are the vertices that are nobody's parent.
private theorem parentGraph_leaves {m : ℕ} [NeZero m] (par : Fin m → Fin m)
    (inst : DecidableRel (parentGraph par).Adj) :
    @Digraph.leaves _ (parentGraph par) _ inst =
      Finset.univ.filter (fun v => ∀ w, ¬ (w ≠ 0 ∧ par w = v)) := by
  ext v
  rw [@Digraph.mem_leaves _ _ _ inst, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ v, h⟩, fun h => h.2⟩

-- The internal vertices are the vertices with a child.
private theorem internalVertices_eq_of {n : ℕ} (T : RootedTree n) [DecidableRel T.graph.Adj]
    (S : Finset (Fin T.vertexCount)) (hS : ∀ v, v ∈ S ↔ ∃ w, T.graph.Adj v w) :
    internalVertices T = S := by
  ext v
  simp [internalVertices, Digraph.mem_leaves, hS]

-- A table that gives each leaf `1` and each internal vertex the sum over its children is the
-- clade size, in a tree whose arcs increase the labels: induction on the label from the top.
private theorem cladeSize_eq_table {n : ℕ} (T : RootedTree n) (sz : Fin T.vertexCount → ℕ)
    (hlt : ∀ u v, T.graph.Adj u v → u < v)
    (hleaf : ∀ v, v ∉ internalVertices T → sz v = 1)
    (hint : ∀ v, v ∈ internalVertices T → sz v = ∑ c ∈ children T.graph v, sz c)
    (v : Fin T.vertexCount) : cladeSize T v = sz v := by
  suffices h : ∀ k, ∀ v : Fin T.vertexCount, T.vertexCount - v = k → cladeSize T v = sz v from
    h _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    by_cases hi : v ∈ internalVertices T
    · rw [cladeSize_eq_sum_children T hi, hint v hi]
      refine Finset.sum_congr rfl fun c hc => ih _ ?_ c rfl
      have hvc : (v : ℕ) < c := hlt v c (by simpa [children] using hc)
      have hc' : (c : ℕ) < T.vertexCount := c.isLt
      omega
    · rw [cladeSize_eq_one T hi, hleaf v hi]

/-! ### The fully balanced tree with four leaves -/

private abbrev bal4 : RootedTree 4 where
  vertexCount := 7
  graph := parentGraph ![0, 0, 0, 1, 1, 2, 2]
  root := 0
  isRootedTree := parentGraph_isRootedTree _ (by decide)
  noUnary v := by
    rw [children_eq]
    revert v
    decide
  leafCount := by
    rw [parentGraph_leaves]
    decide

private theorem bal4_internal : internalVertices bal4 = {0, 1, 2} :=
  internalVertices_eq_of _ _ (by decide)

private theorem bal4_cladeSize (v : Fin 7) : cladeSize bal4 v = ![4, 2, 2, 1, 1, 1, 1] v := by
  refine cladeSize_eq_table bal4 _ (by decide) ?_ ?_ v
  · rw [bal4_internal]
    decide
  · rw [bal4_internal]
    simp only [children_eq]
    decide

/-- The fully balanced tree with four leaves is a GFB tree: the labels `1` and `2` form the two
cherries, and `3` joins them. -/
example : IsGreedyFromBottom bal4 := by
  refine ⟨?_, ![3, 1, 2, 0, 0, 0, 0], by decide, ?_, by decide, ?_⟩
  · intro v hv
    rw [bal4_internal] at hv
    rw [children_eq]
    revert v
    decide
  · have h : ∀ a ∈ internalVertices bal4, ∀ b ∈ internalVertices bal4,
        (![3, 1, 2, 0, 0, 0, 0] : Fin 7 → ℕ) a = ![3, 1, 2, 0, 0, 0, 0] b → a = b := by
      rw [bal4_internal]
      decide
    exact fun a ha b hb hab => h a ha b hb hab
  · simp only [bal4_cladeSize]
    decide

/-! ### The caterpillar with four leaves -/

private abbrev cat4 : RootedTree 4 where
  vertexCount := 7
  graph := parentGraph ![0, 0, 1, 0, 1, 2, 2]
  root := 0
  isRootedTree := parentGraph_isRootedTree _ (by decide)
  noUnary v := by
    rw [children_eq]
    revert v
    decide
  leafCount := by
    rw [parentGraph_leaves]
    decide

private theorem cat4_internal : internalVertices cat4 = {0, 1, 2} :=
  internalVertices_eq_of _ _ (by decide)

private theorem cat4_cladeSize (v : Fin 7) : cladeSize cat4 v = ![4, 3, 2, 1, 1, 1, 1] v := by
  refine cladeSize_eq_table cat4 _ (by decide) ?_ ?_ v
  · rw [cat4_internal]
    decide
  · rw [cat4_internal]
    simp only [children_eq]
    decide

/-- With the labels of the caterpillar digraph, the identity is the required isomorphism. -/
example : IsCaterpillar cat4 :=
  ⟨Equiv.refl _, rfl, by decide⟩

/-- The caterpillar with four leaves is not a GFB tree: when its vertex `1` joins the cherry at `2`
(two leaves) to the leaf `4`, the leaf `3`, whose parent `0` comes later, is a smaller tree. -/
example : ¬ IsGreedyFromBottom cat4 := by
  rintro ⟨-, t, hleaf, -, harc, hgreedy⟩
  have h3 : t 3 = 0 := hleaf 3 (by decide)
  have h12 : t 2 < t 1 := harc 1 2 (by decide)
  have h01 : t 1 < t 0 := harc 0 1 (by decide)
  have h := hgreedy 1 2 3 (by decide) (by omega) (fun p hp => by
    have hp0 : p = 0 := hp.2.symm
    subst hp0
    exact h01.le) (by decide)
  rw [cat4_cladeSize, cat4_cladeSize] at h
  exact absurd h (by decide)

/-! ### The GFB tree with five leaves -/

private abbrev gfb5 : RootedTree 5 where
  vertexCount := 9
  graph := parentGraph ![0, 0, 0, 1, 1, 3, 3, 2, 2]
  root := 0
  isRootedTree := parentGraph_isRootedTree _ (by decide)
  noUnary v := by
    rw [children_eq]
    revert v
    decide
  leafCount := by
    rw [parentGraph_leaves]
    decide

private theorem gfb5_internal : internalVertices gfb5 = {0, 1, 2, 3} :=
  internalVertices_eq_of _ _ (by decide)

private theorem gfb5_cladeSize (v : Fin 9) :
    cladeSize gfb5 v = ![5, 3, 2, 2, 1, 1, 1, 1, 1] v := by
  refine cladeSize_eq_table gfb5 _ (by decide) ?_ ?_ v
  · rw [gfb5_internal]
    decide
  · rw [gfb5_internal]
    simp only [children_eq]
    decide

/-- The tree with five leaves made of a cherry joined to a leaf, then to a second cherry, is a GFB
tree: the cherries get the labels `1` and `2`, the join with the leaf `3`, and the root `4`. -/
example : IsGreedyFromBottom gfb5 := by
  refine ⟨?_, ![4, 3, 2, 1, 0, 0, 0, 0, 0], by decide, ?_, by decide, ?_⟩
  · intro v hv
    rw [gfb5_internal] at hv
    rw [children_eq]
    revert v
    decide
  · have h : ∀ a ∈ internalVertices gfb5, ∀ b ∈ internalVertices gfb5,
        (![4, 3, 2, 1, 0, 0, 0, 0, 0] : Fin 9 → ℕ) a = ![4, 3, 2, 1, 0, 0, 0, 0, 0] b →
          a = b := by
      rw [gfb5_internal]
      decide
    exact fun a ha b hb hab => h a ha b hb hab
  · simp only [gfb5_cladeSize]
    decide

/-! ### Subtree-size products -/

private theorem bal4_product (c : ℝ) :
    subtreeSizeProduct (cladeSizeMetaconcept 4 (by norm_num)) c (treeShape bal4) =
      (4 + c) * (2 + c) ^ 2 := by
  have h0 : cladeSize bal4 0 = 4 := by rw [bal4_cladeSize]; rfl
  have h1 : cladeSize bal4 1 = 2 := by rw [bal4_cladeSize]; rfl
  have h2 : cladeSize bal4 2 = 2 := by rw [bal4_cladeSize]; rfl
  rw [subtreeSizeProduct_treeShape, bal4_internal, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, h0, h1, h2]
  push_cast
  ring

private theorem cat4_product (c : ℝ) :
    subtreeSizeProduct (cladeSizeMetaconcept 4 (by norm_num)) c (treeShape cat4) =
      (4 + c) * (3 + c) * (2 + c) := by
  have h0 : cladeSize cat4 0 = 4 := by rw [cat4_cladeSize]; rfl
  have h1 : cladeSize cat4 1 = 3 := by rw [cat4_cladeSize]; rfl
  have h2 : cladeSize cat4 2 = 2 := by rw [cat4_cladeSize]; rfl
  rw [subtreeSizeProduct_treeShape, cat4_internal, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, h0, h1, h2]
  push_cast
  ring

/-- `π_c` of the GFB tree with five leaves: the clade sizes `5`, `3`, `2`, `2`. -/
example (c : ℝ) :
    subtreeSizeProduct (cladeSizeMetaconcept 5 (by norm_num)) c (treeShape gfb5) =
      (5 + c) * (3 + c) * (2 + c) ^ 2 := by
  have h0 : cladeSize gfb5 0 = 5 := by rw [gfb5_cladeSize]; rfl
  have h1 : cladeSize gfb5 1 = 3 := by rw [gfb5_cladeSize]; rfl
  have h2 : cladeSize gfb5 2 = 2 := by rw [gfb5_cladeSize]; rfl
  have h3 : cladeSize gfb5 3 = 2 := by rw [gfb5_cladeSize]; rfl
  rw [subtreeSizeProduct_treeShape, gfb5_internal, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, h0, h1,
    h2, h3]
  push_cast
  ring

/-- The GFB tree and the caterpillar with four leaves have different shapes: their products for
`c = 0` are `16` and `24`. -/
example : treeShape bal4 ≠ treeShape cat4 := by
  intro h
  have := congrArg (subtreeSizeProduct (cladeSizeMetaconcept 4 (by norm_num)) 0) h
  rw [bal4_product, cat4_product] at this
  norm_num at this

/-- For `c > -2` the product of the GFB tree with four leaves is below that of the caterpillar. -/
example (c : ℝ) (hc : -2 < c) :
    subtreeSizeProduct (cladeSizeMetaconcept 4 (by norm_num)) c (treeShape bal4) <
      subtreeSizeProduct (cladeSizeMetaconcept 4 (by norm_num)) c (treeShape cat4) := by
  rw [bal4_product, cat4_product]
  have h2 : 0 < 2 + c := by linarith
  have h4 : 0 < 4 + c := by linarith
  nlinarith [mul_pos h4 h2]

/-- For `c > -2`, the logarithm of `π_c` is the clade size metaconcept of `x ↦ log (x + c)`; for
the caterpillar with four leaves, both are `log ((4 + c)(3 + c)(2 + c))`. -/
example (c : ℝ) (hc : -2 < c) :
    (cladeSizeMetaconcept 4 (by norm_num)).statistic (fun x => Real.log (x + c)) (treeShape cat4) =
      Real.log ((4 + c) * (3 + c) * (2 + c)) := by
  rw [← log_subtreeSizeProduct _ hc, cat4_product]

end DomainsTest.Biology.Phylogenetics.GreedyFromBottomTree
