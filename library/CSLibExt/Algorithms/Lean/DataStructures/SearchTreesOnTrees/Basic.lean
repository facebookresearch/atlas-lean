/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Logic.Relation

/-!
# Search trees over an underlying tree

The underlying undirected graph and the rooted search tree share vertex labels but need not
share edges. The subtree of a search-tree child is a component after deleting its parent
from the graph induced on the parent's descendant set.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees

open BinarySearchTree

/-- A rooted tree on exactly `Fin n`, with node depth (the root has depth one).
The root is its own parent; all other parent edges strictly decrease depth. -/
structure RootedTree (n : ℕ) where
  /-- **Root of the search tree.**
This vertex is its own parent and has depth one.

Source: Bose et al., [§2, Definition 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the search-tree model; the parent and operation encodings are used here. -/
  root : Fin n
  /-- **Parent map of a search tree.**
Each nonroot points to its parent; the root points to itself.

Source: Bose et al., [§2, Definition 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the search-tree model; the parent and operation encodings are used here. -/
  parent : Fin n → Fin n
  /-- **Node depth in the rooted search tree.**
Depth counts vertices along the root path: the root has depth one and a child has depth
one more than its parent.

Source: Bose et al., [§2, Definition 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the search-tree model; the parent and operation encodings are used here. -/
  depth : Fin n → ℕ
  root_parent : parent root = root
  root_depth : depth root = 1
  parent_depth : ∀ v, v ≠ root → depth v = depth (parent v) + 1

/-- **Child relation of a search tree.**
The second vertex is not the root and its parent is the first vertex.

Source: Bose et al., [§2, Definition 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the search-tree model; the parent and operation encodings are used here. -/
def Child {n : ℕ} (S : RootedTree n) (p v : Fin n) : Prop :=
  v ≠ S.root ∧ S.parent v = p

/-- **Reflexive descendant relation.**
The second vertex is reached from the first by zero or more search-tree child steps.

Source: Bose et al., [§2, Definition 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the search-tree model; the parent and operation encodings are used here. -/
def Descendant {n : ℕ} (S : RootedTree n) (p v : Fin n) : Prop :=
  Relation.ReflTransGen (Child S) p v

/-- **Underlying graph below a deleted search-tree vertex.**
Induce the original graph on the proper descendants of that vertex. Its connected components
determine its child subtrees in a valid search tree.

Source: Bose et al., [§2, Definition 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the search-tree model; the parent and operation encodings are used here. -/
def DeletedSubtree {n : ℕ} (G : SimpleGraph (Fin n)) (S : RootedTree n)
    (r : Fin n) : SimpleGraph {v : Fin n // Descendant S r v ∧ v ≠ r} :=
  G.induce {v | Descendant S r v ∧ v ≠ r}

/-- At every node, its child subtrees are exactly the connected components of its
induced subtree after deleting that node. Thus the same condition holds recursively. -/
def IsSearchTree {n : ℕ} (G : SimpleGraph (Fin n)) (S : RootedTree n) : Prop :=
  G.IsTree ∧ ∀ r,
    ∃ e : {v : Fin n // Child S r v} ≃ (DeletedSubtree G S r).ConnectedComponent,
      ∀ child v, v ∈ (e child).supp ↔ Descendant S child.val v.val

/-- **Search trees over a fixed tree.**
A rooted tree on the same vertex labels is accompanied by the component property at every
vertex and the tree property of the underlying graph.

Source: Bose et al., [§2, Definition 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the search-tree model; the parent and operation encodings are used here. -/
abbrev Tree {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {S : RootedTree n // IsSearchTree G S}

/-- Promote `v` over its parent `p`. A child of `v` moves under `p` exactly when its
subtree contains a neighbor of `p` in the underlying graph. Other parents are preserved. -/
def Rotates {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Tree G) (v : Fin n) : Prop := by
  classical
  exact let p := S.val.parent v
    v ≠ S.val.root ∧
      T.val.root = (if p = S.val.root then v else S.val.root) ∧
      ∀ w, T.val.parent w =
        if w = v then (if p = S.val.root then v else S.val.parent p)
        else if w = p then v
        else if Child S.val v w ∧ ∃ z, Descendant S.val w z ∧ G.Adj p z then p
        else S.val.parent w

/-- Each pointer move and each rotation costs one unit. -/
inductive Primitive (n : ℕ) where
  | child (source target : Fin n)
  | parent
  | rotate

/-- **One general search-tree operation.**
A child or parent move follows an existing tree edge without changing the tree. A rotation
promotes the current vertex while the pointer stays on its key.

Source: Bose et al., [§2, Definitions 2–3, PDF pp. 7–8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
def Step {n : ℕ} {G : SimpleGraph (Fin n)} :
    Primitive n → Tree G × Fin n → Tree G × Fin n → Prop
  | .child p v, (S, x), (T, y) => T = S ∧ x = p ∧ y = v ∧ Child S.val p v
  | .parent, (S, x), (T, y) => T = S ∧ x ≠ S.val.root ∧ y = S.val.parent x
  | .rotate, (S, x), (T, y) => Rotates G S T x ∧ y = x

/-- **General search-tree pointer walk.**
A walk records each unit operation and every visited key, including its initial key.

Source: Bose et al., [§2, Definition 3, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
inductive Walk {n : ℕ} {G : SimpleGraph (Fin n)} :
    List (Primitive n) → Tree G × Fin n → Tree G × Fin n → List (Fin n) → Prop where
  | nil (s : Tree G × Fin n) : Walk [] s s [s.2]
  | cons {op ops s u t visits} :
      Step op s u → Walk ops u t visits → Walk (op :: ops) s t (s.2 :: visits)

/-- **One request in a general search tree.**
A legal walk from the initial root must visit the requested key; it need not finish there.

Source: Bose et al., [§2, Definition 3, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
def Access {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n)
    (ops : List (Primitive n)) (T : Tree G) : Prop :=
  ∃ last visits, Walk ops (S, S.val.root) (T, last) visits ∧ v ∈ visits

/-- The pointer restarts at the current root on every request. The cost is one
for the initial root visit plus one for each primitive operation. -/
def Serves {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) :
    List (Fin n) → List (List (Primitive n)) → Tree G → ℕ → Prop
  | [], [], T, cost => T = S ∧ cost = 0
  | v :: requests, ops :: plan, T, cost =>
      ∃ U tailCost, Access S v ops U ∧ Serves U requests plan T tailCost ∧
        cost = 1 + ops.length + tailCost
  | _, _, _, _ => False

/-- **Downward static search for a vertex.**
A static search consists entirely of child moves, starting at the root and finishing at the
requested vertex in the same tree.

Source: Bose et al., [§2, Definitions 1 and 3, PDF pp. 7–8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
def StaticSearch {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n)
    (ops : List (Primitive n)) : Prop :=
  (∀ op ∈ ops, ∃ p w, op = .child p w) ∧
    ∃ visits, Walk ops (S, S.val.root) (S, v) visits

/-- **Root label of a nonempty binary tree.**
A node carries the specified key at its root; an empty binary tree has no root.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
def BinaryRoot {n : ℕ} (t : BinaryTree (Fin n)) (v : Fin n) : Prop :=
  ∃ l r, t = .node v l r

/-- **Labeled child edge anywhere in a binary tree.**
The parent and child keys occur at consecutive nodes, with either a left or a right edge.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
def BinaryChild {n : ℕ} : BinaryTree (Fin n) → Fin n → Fin n → Prop
  | .nil, _, _ => False
  | .node k l r, p, v =>
      (p = k ∧ (BinaryRoot l v ∨ BinaryRoot r v)) ∨
        BinaryChild l p v ∨ BinaryChild r p v

/-- **Binary operation corresponding to a path-tree operation.**
For a child edge, compare child and parent labels to select left or right. Parent moves and
rotations retain their labels.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
def ToBSTPrimitive {n : ℕ} : Primitive n → BinarySearchTree.AccessModel.Primitive
  | .child p v => if v < p then .left else .right
  | .parent => .parent
  | .rotate => .rotate

/-- The search-tree model, together with its static-search and path specializations. -/
structure Specification where
  static_search : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
    ∃ ops, StaticSearch S v ops ∧ 1 + ops.length = S.val.depth v
  rotation_exists : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
    v ≠ S.val.root → ∃ T, Rotates G S T v
  /-- **Rooted search trees on a path as binary search trees.**
The specification supplies a bijection with strictly ordered binary search trees containing
every key. A node may have only one nonempty child. The other fields constrain roots, child
edges and executions.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the search-tree model; the parent and operation encodings are used here. -/
  path_equiv : ∀ n : ℕ, BinarySearchTree.AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n)
  path_root : ∀ {n : ℕ} (S : BinarySearchTree.AccessModel.Tree n),
    BinaryRoot S.tree ((path_equiv n) S).val.root
  path_child : ∀ {n : ℕ} (S : BinarySearchTree.AccessModel.Tree n) (p v : Fin n),
    Child ((path_equiv n) S).val p v ↔ BinaryChild S.tree p v
  path_serves : ∀ {n : ℕ} (S T : BinarySearchTree.AccessModel.Tree n)
      (requests : List (Fin n)) (plan : List (List BinarySearchTree.AccessModel.Primitive))
      (cost : ℕ),
    BinarySearchTree.AccessModel.Serves S requests plan T cost ↔
      ∃ treePlan : List (List (Primitive n)),
        treePlan.map (List.map ToBSTPrimitive) = plan ∧
          Serves ((path_equiv n) S) requests treePlan ((path_equiv n) T) cost

-- Preserve the projection name in the inherited specification.
attribute [nolint defsWithUnderscore] Specification.path_equiv

-- Shared facts about labels and child edges, used by the path, cursor and rotation proofs.
namespace BinaryEdge

/-- A binary tree with keys in `Fin n`. -/
public abbrev KeyTree (n : ℕ) := BinaryTree (Fin n)
variable {n : ℕ}

/-- The root label belongs to the tree. -/
public theorem root_mem {a : KeyTree n} {v : Fin n} : BinaryRoot a v → v ∈ a := by
  rintro ⟨_, _, rfl⟩; simp

/-- A binary tree has at most one root label. -/
public theorem root_unique {a : KeyTree n} {v w : Fin n} :
    BinaryRoot a v → BinaryRoot a w → v = w := by
  rintro ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h; rfl

/-- Both endpoints of a child edge belong to the tree. -/
public theorem edge_mem {t : KeyTree n} {v w : Fin n} (h : BinaryChild t v w) : v ∈ t ∧ w ∈ t := by
  induction t with
  | nil => contradiction
  | node x a b ia ib =>
    rcases h with ⟨rfl, h | h⟩ | h | h
    · simp [root_mem h]
    · simp [root_mem h]
    · exact ⟨Or.inl (ia h).1, Or.inl (ia h).2⟩
    · exact ⟨Or.inr (.inr (ib h).1), Or.inr (.inr (ib h).2)⟩

/-- Every key in the left subtree of an ordered node is less than the root key. -/
public theorem left_lt {x v : Fin n} {a b : KeyTree n} (h : Ordered (.node x a b)) (hv : v ∈ a) :
    v < x := all_iff_forall_mem.mp h.2.2.1 _ hv
/-- Every key in the right subtree of an ordered node is greater than the root key. -/
public theorem right_lt {x v : Fin n} {a b : KeyTree n} (h : Ordered (.node x a b)) (hv : v ∈ b) :
    x < v := all_iff_forall_mem.mp h.2.2.2 _ hv

/-- In an ordered tree, a parent in the left subtree has exactly the child edges it has
in that subtree. -/
public theorem edgeL {x p w : Fin n} {a b : KeyTree n} (o : Ordered (.node x a b)) (hm : p ∈ a) :
    BinaryChild (.node x a b) p w ↔ BinaryChild a p w := by
  have hp := left_lt o hm
  refine ⟨?_, fun h => Or.inr (.inl h)⟩
  rintro (⟨rfl, _⟩ | h | h)
  · exact (lt_irrefl _ hp).elim
  · exact h
  · exact (lt_asymm hp (right_lt o (edge_mem h).1)).elim

/-- In an ordered tree, a parent in the right subtree has exactly the child edges it has
in that subtree. -/
public theorem edgeR {x p w : Fin n} {a b : KeyTree n} (o : Ordered (.node x a b)) (hm : p ∈ b) :
    BinaryChild (.node x a b) p w ↔ BinaryChild b p w := by
  have hp := right_lt o hm
  refine ⟨?_, fun h => Or.inr (.inr h)⟩
  rintro (⟨rfl, _⟩ | h | h)
  · exact (lt_irrefl _ hp).elim
  · exact (lt_asymm hp (left_lt o (edge_mem h).1)).elim
  · exact h

end BinaryEdge

end Cslib.Algorithms.Lean.SearchTreesOnTrees
