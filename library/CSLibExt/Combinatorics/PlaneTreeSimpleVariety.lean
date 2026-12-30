/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree
public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Simple varieties of plane trees

A sequence $\boldsymbol a = (a_j)_{j \ge 0}$ of nonnegative integers with $a_0 \ge 1$ gives
$a_j$ node types of arity $j$. Trees are the rooted ordered trees of `EulerTourTree.Tree`.

* `NodeTypeCounts`: a sequence $\boldsymbol a$ of nonnegative integers with $a_0 \ge 1$.
* `NodeType`: the node types $N_{\boldsymbol a} = \{(j, i) : j \ge 0,\ 1 \le i \le a_j\}$, and
  `NodeType.arity`: the arity $j$ of the type $(j, i)$.
* `IsTyped`: a rooted ordered tree with labels in $N_{\boldsymbol a}$ in which every vertex
  labelled $(j, i)$ has exactly $j$ children.
* `TypedPlaneTree`: the $\boldsymbol a$-typed plane trees, and `TypedPlaneTree.size`: the number
  of vertices.
* `characteristicSeries`: $\phi_{\boldsymbol a}(u) = \sum_{j \ge 0} a_j u^j$ in
  $\mathbb{Z}[[u]]$.
* `simpleVariety`: the combinatorial class $\mathcal T_{\boldsymbol a}$ of the
  $\boldsymbol a$-typed plane trees, with size the number of vertices.
* `IsRestricted` and `RestrictedPlaneTree`: for $0 \in \Omega \subseteq \mathbb{Z}_{\ge 0}$, the
  unlabelled rooted plane trees in which the number of children of every vertex lies in $\Omega$.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, §I.5.1, pp. 65–66, and §VII.3, Figure VII.4, p. 453.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Combinatorics.PlaneTreeSimpleVariety

open Cslib.Algorithms.Lean

/-- **Sequence of node type counts.** A sequence $\boldsymbol a = (a_j)_{j \ge 0}$ of nonnegative
integers with $a_0 \ge 1$; $a_j$ is the number of node types of arity $j$.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, pp. 65–66. -/
structure NodeTypeCounts where
  /-- The number $a_j$ of node types of arity $j$. -/
  count : ℕ → ℕ
  /-- The convention $a_0 \ge 1$. -/
  one_le_count_zero : 1 ≤ count 0

/-- **Node types of a sequence.** For a sequence $\boldsymbol a$ of node type counts, the set of
node types is $N_{\boldsymbol a} = \{(j, i) : j \ge 0,\ 1 \le i \le a_j\}$, as pairs of natural
numbers.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, pp. 65–66. -/
abbrev NodeType (a : NodeTypeCounts) : Type := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ a.count p.1}

/-- **Arity of a node type.** The node type $(j, i)$ has arity $j$. -/
def NodeType.arity {a : NodeTypeCounts} (r : NodeType a) : ℕ := r.val.1

/-- **Typed plane tree condition.** A rooted ordered tree with vertex labels in $N_{\boldsymbol a}$
is $\boldsymbol a$-typed when every vertex labelled $(j, i)$ has exactly $j$ children: the root
label has arity equal to the number of root subtrees, and every root subtree is
$\boldsymbol a$-typed.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, pp. 65–66. -/
inductive IsTyped (a : NodeTypeCounts) : EulerTourTree.Tree (NodeType a) → Prop
  | node (r : NodeType a) (cs : List (EulerTourTree.Tree (NodeType a)))
      (length_eq : cs.length = r.arity)
      (typed : ∀ c ∈ cs, IsTyped a c) : IsTyped a (.node r cs)

/-- **Typed plane trees.** The $\boldsymbol a$-typed plane trees: rooted ordered trees with vertex
labels in $N_{\boldsymbol a}$ in which every vertex labelled $(j, i)$ has exactly $j$ children.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, pp. 65–66. -/
abbrev TypedPlaneTree (a : NodeTypeCounts) : Type :=
  {t : EulerTourTree.Tree (NodeType a) // IsTyped a t}

/-- **Size of a typed plane tree.** The size of an $\boldsymbol a$-typed plane tree is its number
of vertices. -/
def TypedPlaneTree.size {a : NodeTypeCounts} (t : TypedPlaneTree a) : ℕ := t.val.size

/-- **Characteristic series of a sequence.** The characteristic series of a sequence
$\boldsymbol a$ of node type counts is the formal power series
$\phi_{\boldsymbol a}(u) = \sum_{j \ge 0} a_j u^j$ in $\mathbb{Z}[[u]]$.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, pp. 65–66. -/
noncomputable def characteristicSeries (a : NodeTypeCounts) : PowerSeries ℤ :=
  PowerSeries.mk fun j => (a.count j : ℤ)

private theorem length_le_sum_size {V : Type*} (cs : List (EulerTourTree.Tree V)) :
    cs.length ≤ (cs.map EulerTourTree.Tree.size).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := EulerTourTree.Tree.size_pos c
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem size_le_sum_size {V : Type*} {cs : List (EulerTourTree.Tree V)}
    {c : EulerTourTree.Tree V} (hc : c ∈ cs) :
    c.size ≤ (cs.map EulerTourTree.Tree.size).sum := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | h
    · omega
    · have := ih h
      omega

private theorem finite_lists {α : Type*} {F : Set α} (hF : F.Finite) (k : ℕ) :
    {cs : List α | cs.length = k ∧ ∀ c ∈ cs, c ∈ F}.Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : List α)).subset
    rintro (_ | ⟨c, cs⟩) ⟨hlen, -⟩
    · exact Set.mem_singleton _
    · simp at hlen
  | succ k ih =>
    apply (hF.image2 (fun c cs => c :: cs) ih).subset
    rintro (_ | ⟨c, cs⟩) ⟨hlen, hmem⟩
    · simp at hlen
    · exact ⟨c, hmem c (by simp), cs,
        ⟨by simpa using hlen, fun d hd => hmem d (List.mem_cons_of_mem c hd)⟩, rfl⟩

private theorem finite_nodeType_lt (a : NodeTypeCounts) (n : ℕ) :
    {r : NodeType a | r.arity < n}.Finite := by
  have h : {p : ℕ × ℕ | p.1 < n ∧ p.2 ≤ a.count p.1}.Finite := by
    apply ((Set.finite_Iio n).biUnion fun j _ =>
      (Set.finite_singleton j).prod (Set.finite_Iic (a.count j))).subset
    rintro ⟨j, i⟩ ⟨hj, hi⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic, Set.mem_Iio]
    exact ⟨j, hj, rfl, hi⟩
  exact (Set.Finite.preimage (f := (Subtype.val : NodeType a → ℕ × ℕ))
    (fun _ _ _ _ hxy => Subtype.ext hxy) h).subset fun r hr => ⟨hr, r.2.2⟩

/-- For every $n$, there are finitely many $\boldsymbol a$-typed rooted ordered trees with $n$
vertices. -/
private theorem finite_isTyped_size (a : NodeTypeCounts) (n : ℕ) :
    {t : EulerTourTree.Tree (NodeType a) | IsTyped a t ∧ t.size = n}.Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hF : (⋃ m ∈ Set.Iio n,
        {t : EulerTourTree.Tree (NodeType a) | IsTyped a t ∧ t.size = m}).Finite :=
      (Set.finite_Iio n).biUnion fun m hm => ih m hm
    apply ((finite_nodeType_lt a n).biUnion fun r _ =>
      (finite_lists hF r.arity).image (EulerTourTree.Tree.node r)).subset
    rintro t ⟨ht, hsize⟩
    cases ht with
    | node r cs hlen hcs =>
      simp only [EulerTourTree.Tree.size] at hsize
      refine Set.mem_biUnion (x := r) (show r.arity < n from ?_)
        ⟨cs, ⟨hlen, fun c hc => ?_⟩, rfl⟩
      · have := length_le_sum_size cs
        omega
      · have := size_le_sum_size hc
        exact Set.mem_biUnion (x := c.size) (show c.size < n by omega) ⟨hcs c hc, rfl⟩

/-- **Finite size layers of typed plane trees.** For every natural number $n$, only finitely many
$\boldsymbol a$-typed plane trees have $n$ vertices. -/
theorem TypedPlaneTree.finite_size_eq (a : NodeTypeCounts) (n : ℕ) :
    Finite {t : TypedPlaneTree a // t.size = n} :=
  have := (finite_isTyped_size a n).to_subtype
  Finite.of_injective
    (fun t => (⟨t.1.1, t.1.2, t.2⟩ :
      {t : EulerTourTree.Tree (NodeType a) | IsTyped a t ∧ t.size = n}))
    fun x y hxy => by
      have h := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h)

/-- **Simple variety of plane trees.** Let $\boldsymbol a = (a_j)_{j \ge 0}$ be a sequence of
nonnegative integers with $a_0 \ge 1$, with node types
$N_{\boldsymbol a} = \{(j, i) : j \ge 0,\ 1 \le i \le a_j\}$, the type $(j, i)$ having
arity $j$. An $\boldsymbol a$-typed plane tree is a rooted ordered tree with vertex labels in
$N_{\boldsymbol a}$ in which every vertex labelled $(j, i)$ has exactly $j$ children, and its size
is its number of vertices. The class $\mathcal T_{\boldsymbol a}$ of all $\boldsymbol a$-typed
plane trees with this size map is the unlabelled plane simple variety of trees with characteristic
series $\phi_{\boldsymbol a}(u) = \sum_{j \ge 0} a_j u^j$ (`characteristicSeries`); it is a
combinatorial class: for every $n$ only finitely many $\boldsymbol a$-typed plane trees have $n$
vertices.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, pp. 65–66, and §VII.3, Figure VII.4, p. 453. -/
def simpleVariety (a : NodeTypeCounts) : MetaMathlibExt.CombinatorialClass where
  Obj := TypedPlaneTree a
  countable_obj :=
    have := TypedPlaneTree.finite_size_eq a
    Countable.of_equiv _ (Equiv.sigmaFiberEquiv TypedPlaneTree.size)
  size := TypedPlaneTree.size
  finite_layer := TypedPlaneTree.finite_size_eq a

/-- **Degree-restricted plane tree condition.** For a set $\Omega$ of natural numbers, an
unlabelled rooted plane tree (a rooted ordered tree with vertex labels in `Unit`) is
$\Omega$-restricted when the number of children of each of its vertices belongs to $\Omega$: the
root has a number of children in $\Omega$, and every root subtree is $\Omega$-restricted.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, p. 65. -/
inductive IsRestricted (Ω : Set ℕ) : EulerTourTree.Tree Unit → Prop
  | node (u : Unit) (cs : List (EulerTourTree.Tree Unit)) (length_mem : cs.length ∈ Ω)
      (restricted : ∀ c ∈ cs, IsRestricted Ω c) : IsRestricted Ω (.node u cs)

/-- **Ω-restricted plane trees.** For $0 \in \Omega \subseteq \mathbb{Z}_{\ge 0}$, an
$\Omega$-restricted plane tree is an unlabelled rooted plane tree (a rooted ordered tree with
vertex labels in `Unit`) in which the number of children of each vertex belongs to $\Omega$.
The hypothesis $0 \in \Omega$ is the source's convention, which makes the one-vertex tree
$\Omega$-restricted; the definition does not use it.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §I.5.1, p. 65. -/
def RestrictedPlaneTree (Ω : Set ℕ) (_hΩ : 0 ∈ Ω) : Type :=
  {t : EulerTourTree.Tree Unit // IsRestricted Ω t}

end Cslib.Combinatorics.PlaneTreeSimpleVariety
