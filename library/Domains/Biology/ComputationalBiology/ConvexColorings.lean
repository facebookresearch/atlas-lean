/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Number of convex colorings of a rooted binary tree

A `k`-state character on the leaves of a rooted phylogenetic tree `T` with `n` leaves is a
partition of the leaf set into `k` nonempty classes (colors, up to renaming). It is *convex*
(homoplasy-free) when the coloring can be extended to some internal vertices so that each color
class induces a connected rooted subgraph. Let `p_k(T)` be the number of convex `k`-colorings of
the leaves and `p(T) = ∑_{k ≥ 1} p_k(T)`.

**Theorem** (Alexeev and Alekseyev 2016, Theorem 1 in Section 2.1, quoting Steel 1992): if `T`
is a rooted binary tree with `n` leaves, then `p_k(T) = C(2n-k-1, k-1)` for `1 ≤ k ≤ n`, and
`p(T) = F_{2n-1}` where `F_m` is the `m`-th Fibonacci number (`F_1 = F_2 = 1`).

Trees are planar drawings (`PlaneTree`), the repository's notion of rooted binary tree: every
rooted binary phylogenetic tree (`RootedBinaryTree`, the quotient of drawings by swaps of
children) has such a drawing. Colors up to renaming are `Finpartition`s of the leaf set.
Convexity (`IsConvexPartition`) says each block extends to a connected vertex set, with the
extensions pairwise disjoint. The counts are `convexColoringCount` (`p_k`) and
`convexColoringTotal` (`p`, summed over `k ≤ n`; the `k = 0` summand vanishes on the nonempty
leaf set of a tree). `Nat.fib m` agrees with `F_m` for `m ≥ 1`.

## Main results

* `convexColoringCount_eq_choose_and_total_eq_fib`: `p_k(T) = C(2n-k-1, k-1)` for `1 ≤ k ≤ n`,
  and `p(T) = F_{2n-1}`.

## Implementation notes

The declarations keep the names they had as wanted statements.

The proof is a recursion on the tree, derived here. At a node with subtrees `l` and `r`, a convex
partition restricts to convex partitions of the leaves of `l` and of `r`, and at most one of its
blocks has leaves in both: the vertex set of such a block contains the root of the node and the
roots of both subtrees. Call a block *open* when some extension puts the root of the tree in its
vertex set. Every convex partition of the node either combines a convex partition of each
subtree, or merges an open block of the left subtree with an open block of the right one; and a
block of the node is open exactly when it is the merged block, or an open block of one subtree
combined with a convex partition of the other. With `P_T` the generating polynomial of convex
partitions by number of blocks and `U_T` that of convex partitions with a marked open block, by
number of the other blocks, this gives `P = P_l P_r + x U_l U_r` and
`U = U_l U_r + U_l P_r + P_l U_r`, with `P = x` and `U = 1` at a leaf. These are the recursions of
the entries of the powers of the matrix `[[x, x], [1, x + 1]]`, so `P_T` and `U_T` depend only on
the number of leaves; induction gives their coefficients as binomial coefficients, and the
diagonal sums of Pascal's triangle give the Fibonacci number.

## References

* N. Alexeev and M. A. Alekseyev, "Combinatorial scoring of phylogenetic networks",
  arXiv:1602.02841v2 (2016), doi:10.48550/arXiv.1602.02841, Theorem 1 (Section 2.1); the arXiv
  record gives the published version as Lecture Notes in Computer Science 9797 (2016), 560-572,
  doi:10.1007/978-3-319-42634-1_45.
* M. Steel (1992), Proposition 1, as cited by Alexeev and Alekseyev (2016), arXiv:1602.02841v2,
  Theorem 1 ("[5, Proposition 1]"; their reference [5] is "The complexity of reconstructing trees
  from qualitative characters and subtrees", Journal of Classification 9(1) (1992), 91-116).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α : Type} [DecidableEq α]

/-- The vertices of a planar tree: a leaf is a single vertex, and an internal vertex carries a
root together with the vertices of its two subtrees. -/
def Vert : PlaneTree α → Type _
  | .leaf _ => Unit
  | .node l r => Unit ⊕ Vert l ⊕ Vert r

/-- The root vertex of a planar tree. -/
def rootOf : (t : PlaneTree α) → Vert t
  | .leaf _ => ()
  | .node _ _ => .inl ()

/-- Adjacency of vertices of a planar tree: the root is adjacent to the roots of its two
subtrees, and vertices within a subtree keep the adjacency of that subtree. -/
def Adj : (t : PlaneTree α) → Vert t → Vert t → Prop
  | .leaf _, _, _ => False
  | .node l _, .inl _, .inr (.inl v) => v = rootOf l
  | .node l _, .inr (.inl v), .inl _ => v = rootOf l
  | .node _ r, .inl _, .inr (.inr w) => w = rootOf r
  | .node _ r, .inr (.inr w), .inl _ => w = rootOf r
  | .node l _, .inr (.inl v), .inr (.inl v') => Adj l v v'
  | .node _ r, .inr (.inr w), .inr (.inr w') => Adj r w w'
  | .node _ _, .inl _, .inl _ => False
  | .node _ _, .inr (.inl _), .inr (.inr _) => False
  | .node _ _, .inr (.inr _), .inr (.inl _) => False

/-- Paths within a vertex set: the trivial path at a vertex of the set, extended by adjacency
steps staying in the set. -/
inductive PathIn (t : PlaneTree α) (S : Finset (Vert t)) : Vert t → Vert t → Prop
  | refl (u : Vert t) (h : u ∈ S) : PathIn t S u u
  | step {u v w : Vert t} : PathIn t S u v → Adj t v w → w ∈ S → PathIn t S u w

/-- A vertex set is connected when any two of its vertices are joined by a path in it. -/
def IsConnectedSet (t : PlaneTree α) (S : Finset (Vert t)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, PathIn t S u v

/-- The set of leaf labels of a planar tree. -/
def leafFinset : PlaneTree α → Finset α
  | .leaf a => {a}
  | .node l r => leafFinset l ∪ leafFinset r

/-- The vertex carrying the leaf label `a` (leaf labels are assumed distinct; for a repeated
label, the leftmost leaf). -/
def leafVert : (t : PlaneTree α) → ∀ (a : α), a ∈ leafFinset t → Vert t
  | .leaf _, _, _ => ()
  | .node l r, a, h =>
      if hl : a ∈ leafFinset l then .inr (.inl (leafVert l a hl))
      else .inr (.inr (leafVert r a ((Finset.mem_union.mp h).resolve_left hl)))

/-- A partition of the leaf set is **convex** when each block extends to a connected vertex set,
with the extensions of distinct blocks pairwise disjoint: the coloring extends to some internal
vertices so that each color class induces a connected subgraph. -/
def IsConvexPartition (t : PlaneTree α) (F : Finpartition (leafFinset t)) : Prop :=
  ∃ S : (B : Finset α) → B ∈ F.parts → Finset (Vert t),
    (∀ B hB a ha, a ∈ B → leafVert t a ha ∈ S B hB) ∧
    (∀ B hB, IsConnectedSet t (S B hB)) ∧
    ∀ B hB B' hB', B ≠ B' → Disjoint (S B hB) (S B' hB')

open Classical in
/-- The number `p_k(T)` of convex `k`-colorings of the leaves: convex partitions into exactly
`k` nonempty blocks. -/
noncomputable def convexColoringCount (t : PlaneTree α) (k : ℕ) : ℕ :=
  Fintype.card {F : Finpartition (leafFinset t) // F.parts.card = k ∧ IsConvexPartition t F}

open Classical in
/-- The total number `p(T) = ∑_{k ≥ 1} p_k(T)` of convex colorings of the leaves. -/
noncomputable def convexColoringTotal (t : PlaneTree α) : ℕ :=
  ∑ k ∈ Finset.range ((leafFinset t).card + 1), convexColoringCount t k

end WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

namespace WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α : Type}

/-- Equality of vertices is decidable. -/
@[instance_reducible] private def vertDecEq : (t : PlaneTree α) → DecidableEq (Vert t)
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node l r =>
    @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq Unit))
      (@instDecidableEqSum _ _ (vertDecEq l) (vertDecEq r))

attribute [local instance] vertDecEq

/-! ### The polynomials of the powers of a matrix -/

section Algebra

open Polynomial Finset

private noncomputable def AB : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (1, 0)
  | n + 1 => (X * ((AB n).1 + (AB n).2), (AB n).1 + (1 + X) * (AB n).2)

private theorem AB_add (a b : ℕ) :
    (AB (a + b)).1 = (AB a).1 * (AB b).1 + X * (AB a).2 * (AB b).2 ∧
    (AB (a + b)).2 = (AB a).2 * (AB b).2 + (AB a).2 * (AB b).1 + (AB a).1 * (AB b).2 := by
  induction b with
  | zero => simp [AB]
  | succ b ih =>
    rw [← add_assoc]
    simp only [AB]
    rw [ih.1, ih.2]
    constructor <;> ring

private theorem coeff_AB (n : ℕ) :
    (∀ k, ((AB (n + 1)).1).coeff (k + 1) = (2 * n - k).choose k) ∧
    ((AB (n + 1)).1).coeff 0 = 0 ∧
    ∀ j, ((AB (n + 1)).2).coeff j = (2 * n + 1 - j).choose j := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, by simp [AB], fun j => ?_⟩
    · simp only [AB, add_zero, mul_one, coeff_X]
      rcases k with _ | k <;> simp
    · simp only [AB, mul_zero, add_zero, coeff_one]
      rcases j with _ | _ | j <;> simp
  | succ n ih =>
    obtain ⟨hA, hA0, hB⟩ := ih
    refine ⟨fun k => ?_, by simp [AB], fun j => ?_⟩
    · rw [show n + 1 + 1 = (n + 1) + 1 from rfl]
      simp only [AB] at hA hA0 hB ⊢
      rw [coeff_X_mul, coeff_add]
      rcases k with _ | k
      · rw [hA0, hB]; simp
      · rw [hA, hB]
        rcases le_or_gt k (2 * n) with hk | hk
        · rw [show 2 * n + 1 - (k + 1) = 2 * n - k by omega,
            show 2 * (n + 1) - (k + 1) = (2 * n - k) + 1 by omega, Nat.choose_succ_succ']
        · rw [show 2 * n - k = 0 by omega, show 2 * n + 1 - (k + 1) = 0 by omega,
            show 2 * (n + 1) - (k + 1) = 0 by omega]
          simp [Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
    · simp only [AB] at hA hA0 hB ⊢
      rw [add_mul, one_mul, coeff_add, coeff_add]
      rcases j with _ | j
      · rw [hA0, hB, coeff_X_mul_zero]; simp
      · rw [hA, hB, coeff_X_mul, hB]
        rcases le_or_gt j (2 * n) with hj | hj
        · rw [show 2 * n + 1 - (j + 1) = 2 * n - j by omega,
            show 2 * n + 1 - j = (2 * n - j) + 1 by omega,
            show 2 * (n + 1) + 1 - (j + 1) = ((2 * n - j) + 1) + 1 by omega,
            Nat.choose_succ_succ' ((2 * n - j) + 1), Nat.choose_succ_succ' (2 * n - j)]
          ring
        · rw [show 2 * n - j = 0 by omega, show 2 * n + 1 - (j + 1) = 0 by omega]
          rw [show 2 * n + 1 - j = 0 by omega]
          rcases Nat.lt_or_ge j (2 * n + 2) with hj' | hj'
          · rw [show 2 * (n + 1) + 1 - (j + 1) = 1 by omega]
            simp [Nat.choose_eq_zero_of_lt (show 0 < j by omega),
              Nat.choose_eq_zero_of_lt (show 1 < j + 1 by omega)]
          · rw [show 2 * (n + 1) + 1 - (j + 1) = 0 by omega]
            simp [Nat.choose_eq_zero_of_lt (show 0 < j by omega)]

private theorem sum_choose_eq_fib (N : ℕ) :
    ∑ k ∈ range (N + 1), (2 * N - k).choose k = Nat.fib (2 * N + 1) := by
  have h1 : ∑ p ∈ antidiagonal (2 * N), p.1.choose p.2 =
      ∑ k ∈ range (2 * N + 1), (2 * N - k).choose k := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => i.choose j),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    congr 1; omega
  rw [Nat.fib_succ_eq_sum_choose, h1]
  refine Finset.sum_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega) ?_
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  exact Nat.choose_eq_zero_of_lt (by omega)

end Algebra

/-! ### Paths -/

private theorem adj_symm : ∀ (t : PlaneTree α) (u v : Vert t), Adj t u v → Adj t v u
  | .leaf _, _, _, h => h.elim
  | .node l r, u, v, h => by
    rcases u with ⟨⟩ | u | u <;> rcases v with ⟨⟩ | v | v <;>
      first
      | exact h
      | exact adj_symm l u v h
      | exact adj_symm r u v h

section PathIn

variable {t : PlaneTree α} {S S' : Finset (Vert t)} {u v w : Vert t}

private theorem PathIn.left_mem (h : PathIn t S u v) : u ∈ S := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

private theorem PathIn.right_mem (h : PathIn t S u v) : v ∈ S := by
  cases h with
  | refl hu => exact hu
  | step _ _ hw => exact hw

private theorem PathIn.trans (h₁ : PathIn t S u v) (h₂ : PathIn t S v w) : PathIn t S u w := by
  induction h₂ with
  | refl _ => exact h₁
  | step _ hadj hw ih => exact .step ih hadj hw

private theorem PathIn.symm (h : PathIn t S u v) : PathIn t S v u := by
  induction h with
  | refl hu => exact .refl _ hu
  | step hp hadj hw ih =>
    exact (PathIn.step (.refl _ hw) (adj_symm _ _ _ hadj) hp.right_mem).trans ih

private theorem PathIn.mono (h : PathIn t S u v) (hS : S ⊆ S') : PathIn t S' u v := by
  induction h with
  | refl hu => exact .refl _ (hS hu)
  | step _ hadj hw ih => exact .step ih hadj (hS hw)

end PathIn

/-- The root of a node. -/
private def rt {l r : PlaneTree α} : Vert (.node l r) := Sum.inl ()

/-- A vertex of the left subtree, as a vertex of the node. -/
private def vl {l r : PlaneTree α} (v : Vert l) : Vert (.node l r) := Sum.inr (Sum.inl v)

/-- A vertex of the right subtree, as a vertex of the node. -/
private def vr {l r : PlaneTree α} (v : Vert r) : Vert (.node l r) := Sum.inr (Sum.inr v)

private theorem vl_injective {l r : PlaneTree α} : Function.Injective (vl (l := l) (r := r)) :=
  fun _ _ h => Sum.inl_injective (Sum.inr_injective h)

private theorem vr_injective {l r : PlaneTree α} : Function.Injective (vr (l := l) (r := r)) :=
  fun _ _ h => Sum.inr_injective (Sum.inr_injective h)

section Node

variable {l r : PlaneTree α}

private theorem rt_ne_vl {v : Vert l} : (rt : Vert (.node l r)) ≠ vl v := fun h => by cases h
private theorem vr_ne_vl {w : Vert r} {v : Vert l} : (vr w : Vert (.node l r)) ≠ vl v :=
  fun h => by cases h
private theorem rt_ne_vr {w : Vert r} : (rt : Vert (.node l r)) ≠ vr w := fun h => by cases h
private theorem vl_ne_vr {v : Vert l} {w : Vert r} : (vl v : Vert (.node l r)) ≠ vr w :=
  fun h => by cases h

private theorem adj_vl_vl {u v : Vert l} : Adj (.node l r) (vl u) (vl v) ↔ Adj l u v := Iff.rfl
private theorem adj_vr_vr {u v : Vert r} : Adj (.node l r) (vr u) (vr v) ↔ Adj r u v := Iff.rfl
private theorem adj_vl_rt {u : Vert l} : Adj (.node l r) (vl u) rt ↔ u = rootOf l := Iff.rfl
private theorem adj_rt_vl {u : Vert l} : Adj (.node l r) rt (vl u) ↔ u = rootOf l := Iff.rfl
private theorem adj_vr_rt {u : Vert r} : Adj (.node l r) (vr u) rt ↔ u = rootOf r := Iff.rfl
private theorem adj_rt_vr {u : Vert r} : Adj (.node l r) rt (vr u) ↔ u = rootOf r := Iff.rfl

private theorem PathIn.map_left {S : Finset (Vert l)} {u v : Vert l} (h : PathIn l S u v) :
    PathIn (.node l r) (S.image vl) (vl u) (vl v) := by
  induction h with
  | refl hu => exact .refl _ (Finset.mem_image_of_mem _ hu)
  | step _ hadj hw ih => exact .step ih (adj_vl_vl.2 hadj) (Finset.mem_image_of_mem _ hw)

private theorem PathIn.map_right {S : Finset (Vert r)} {u v : Vert r} (h : PathIn r S u v) :
    PathIn (.node l r) (S.image vr) (vr u) (vr v) := by
  induction h with
  | refl hu => exact .refl _ (Finset.mem_image_of_mem _ hu)
  | step _ hadj hw ih => exact .step ih (adj_vr_vr.2 hadj) (Finset.mem_image_of_mem _ hw)

/-- The vertices of the left subtree in a set of vertices of the node. -/
private noncomputable def preL (S : Finset (Vert (.node l r))) : Finset (Vert l) :=
  S.preimage vl vl_injective.injOn

/-- The vertices of the right subtree in a set of vertices of the node. -/
private noncomputable def preR (S : Finset (Vert (.node l r))) : Finset (Vert r) :=
  S.preimage vr vr_injective.injOn

private theorem mem_preL {S : Finset (Vert (.node l r))} {v : Vert l} : v ∈ preL S ↔ vl v ∈ S :=
  Finset.mem_preimage

private theorem mem_preR {S : Finset (Vert (.node l r))} {v : Vert r} : v ∈ preR S ↔ vr v ∈ S :=
  Finset.mem_preimage

/-- A path of the node that starts in the left subtree: while it ends there, the left subtree
contains a path between the same ends; once it has left, it has passed through the root and the
left subtree contains a path from its start to its root. -/
private theorem PathIn.proj_left_aux {S : Finset (Vert (.node l r))} {u : Vert l}
    {y : Vert (.node l r)} (h : PathIn (.node l r) S (vl u) y) :
    (∀ v, y = vl v → PathIn l (preL S) u v) ∧
      ((∀ v, y ≠ vl v) → PathIn l (preL S) u (rootOf l) ∧ rt ∈ S) := by
  induction h with
  | refl hy =>
    refine ⟨fun v hv => ?_, fun hne => (hne u rfl).elim⟩
    rw [← vl_injective hv]
    exact .refl _ (mem_preL.2 hy)
  | @step y z hp hadj hz ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    rcases y with ⟨⟩ | y | y <;> rcases z with ⟨⟩ | z | z
    · exact hadj.elim
    · -- from the root into the left subtree
      have hz' : z = rootOf l := adj_rt_vl.1 hadj
      have := ih₂ (fun v h => rt_ne_vl h)
      refine ⟨fun v hv => ?_, fun hne => (hne z rfl).elim⟩
      rw [← vl_injective hv, hz']
      exact this.1
    · exact ⟨fun v hv => (vr_ne_vl hv).elim, fun _ => ih₂ (fun v h => rt_ne_vl h)⟩
    · -- from the left subtree to the root
      have hy' : y = rootOf l := adj_vl_rt.1 hadj
      refine ⟨fun v hv => (rt_ne_vl hv).elim, fun _ => ⟨?_, hz⟩⟩
      rw [← hy']
      exact ih₁ y rfl
    · refine ⟨fun v hv => ?_, fun hne => (hne z rfl).elim⟩
      rw [← vl_injective hv]
      exact .step (ih₁ y rfl) (adj_vl_vl.1 hadj) (mem_preL.2 hz)
    · exact hadj.elim
    · exact ⟨fun v hv => (rt_ne_vl hv).elim, fun _ => ih₂ (fun v h => vr_ne_vl h)⟩
    · exact hadj.elim
    · exact ⟨fun v hv => (vr_ne_vl hv).elim, fun _ => ih₂ (fun v h => vr_ne_vl h)⟩

private theorem PathIn.proj_right_aux {S : Finset (Vert (.node l r))} {u : Vert r}
    {y : Vert (.node l r)} (h : PathIn (.node l r) S (vr u) y) :
    (∀ v, y = vr v → PathIn r (preR S) u v) ∧
      ((∀ v, y ≠ vr v) → PathIn r (preR S) u (rootOf r) ∧ rt ∈ S) := by
  induction h with
  | refl hy =>
    refine ⟨fun v hv => ?_, fun hne => (hne u rfl).elim⟩
    rw [← vr_injective hv]
    exact .refl _ (mem_preR.2 hy)
  | @step y z hp hadj hz ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    rcases y with ⟨⟩ | y | y <;> rcases z with ⟨⟩ | z | z
    · exact hadj.elim
    · exact ⟨fun v hv => (vl_ne_vr hv).elim, fun _ => ih₂ (fun v h => rt_ne_vr h)⟩
    · -- from the root into the right subtree
      have hz' : z = rootOf r := adj_rt_vr.1 hadj
      have := ih₂ (fun v h => rt_ne_vr h)
      refine ⟨fun v hv => ?_, fun hne => (hne z rfl).elim⟩
      rw [← vr_injective hv, hz']
      exact this.1
    · exact ⟨fun v hv => (rt_ne_vr hv).elim, fun _ => ih₂ (fun v h => vl_ne_vr h)⟩
    · exact ⟨fun v hv => (vl_ne_vr hv).elim, fun _ => ih₂ (fun v h => vl_ne_vr h)⟩
    · exact hadj.elim
    · -- from the right subtree to the root
      have hy' : y = rootOf r := adj_vr_rt.1 hadj
      refine ⟨fun v hv => (rt_ne_vr hv).elim, fun _ => ⟨?_, hz⟩⟩
      rw [← hy']
      exact ih₁ y rfl
    · exact hadj.elim
    · refine ⟨fun v hv => ?_, fun hne => (hne z rfl).elim⟩
      rw [← vr_injective hv]
      exact .step (ih₁ y rfl) (adj_vr_vr.1 hadj) (mem_preR.2 hz)

/-- A path of the node between two vertices of the left subtree gives one in the left subtree. -/
private theorem PathIn.proj_left {S : Finset (Vert (.node l r))} {u v : Vert l}
    (h : PathIn (.node l r) S (vl u) (vl v)) : PathIn l (preL S) u v :=
  (PathIn.proj_left_aux h).1 v rfl

/-- A path of the node between two vertices of the right subtree gives one in the right
subtree. -/
private theorem PathIn.proj_right {S : Finset (Vert (.node l r))} {u v : Vert r}
    (h : PathIn (.node l r) S (vr u) (vr v)) : PathIn r (preR S) u v :=
  (PathIn.proj_right_aux h).1 v rfl

/-- A path of the node from the left subtree to the right subtree passes through the root of
the node and the roots of both subtrees. -/
private theorem PathIn.straddle {S : Finset (Vert (.node l r))} {u : Vert l} {w : Vert r}
    (h : PathIn (.node l r) S (vl u) (vr w)) :
    rt ∈ S ∧ rootOf l ∈ preL S ∧ rootOf r ∈ preR S := by
  obtain ⟨h₁, h₂⟩ := (PathIn.proj_left_aux h).2 (fun _ hv => vr_ne_vl hv)
  obtain ⟨h₃, -⟩ := (PathIn.proj_right_aux h.symm).2 (fun _ hv => vl_ne_vr hv)
  exact ⟨h₂, h₁.right_mem, h₃.right_mem⟩

/-- A path of the node from its root into the left subtree passes through the root of the left
subtree. -/
private theorem PathIn.root_left {S : Finset (Vert (.node l r))} {u : Vert l}
    (h : PathIn (.node l r) S rt (vl u)) : rootOf l ∈ preL S :=
  ((PathIn.proj_left_aux h.symm).2 (fun _ hv => rt_ne_vl hv)).1.right_mem

/-- A path of the node from its root into the right subtree passes through the root of the
right subtree. -/
private theorem PathIn.root_right {S : Finset (Vert (.node l r))} {u : Vert r}
    (h : PathIn (.node l r) S rt (vr u)) : rootOf r ∈ preR S :=
  ((PathIn.proj_right_aux h.symm).2 (fun _ hv => rt_ne_vr hv)).1.right_mem

end Node

/-! ### Connected vertex sets -/

section Connected

variable {t : PlaneTree α}

private theorem isConnectedSet_singleton (x : Vert t) : IsConnectedSet t {x} := by
  intro u hu v hv
  rw [Finset.mem_singleton] at hu hv
  subst hu hv
  exact .refl _ (Finset.mem_singleton_self _)

private theorem isConnectedSet_pair {x y : Vert t} (h : Adj t x y) : IsConnectedSet t {x, y} := by
  have hxy : PathIn t {x, y} x y := .step (.refl _ (by simp)) h (by simp)
  intro u hu v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .refl _ (by simp)
  · exact hxy
  · exact hxy.symm
  · exact .refl _ (by simp)

private theorem isConnectedSet_union {A B : Finset (Vert t)} {x : Vert t}
    (hA : IsConnectedSet t A) (hB : IsConnectedSet t B) (hxA : x ∈ A) (hxB : x ∈ B) :
    IsConnectedSet t (A ∪ B) := by
  have hA' : ∀ u ∈ A, PathIn t (A ∪ B) u x := fun u hu =>
    (hA u hu x hxA).mono Finset.subset_union_left
  have hB' : ∀ u ∈ B, PathIn t (A ∪ B) u x := fun u hu =>
    (hB u hu x hxB).mono Finset.subset_union_right
  have h : ∀ u ∈ A ∪ B, PathIn t (A ∪ B) u x := fun u hu => by
    rcases Finset.mem_union.1 hu with hu | hu
    · exact hA' u hu
    · exact hB' u hu
  intro u hu v hv
  exact (h u hu).trans (h v hv).symm

end Connected

section NodeConnected

variable {l r : PlaneTree α}

private theorem isConnectedSet_image_left {S : Finset (Vert l)} (h : IsConnectedSet l S) :
    IsConnectedSet (.node l r) (S.image vl) := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  exact (h u hu v hv).map_left

private theorem isConnectedSet_image_right {S : Finset (Vert r)} (h : IsConnectedSet r S) :
    IsConnectedSet (.node l r) (S.image vr) := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  exact (h u hu v hv).map_right

/-- A connected set of the left subtree containing its root, together with the root of the
node. -/
private theorem isConnectedSet_image_left_root {S : Finset (Vert l)} (h : IsConnectedSet l S)
    (hr : rootOf l ∈ S) : IsConnectedSet (.node l r) (S.image vl ∪ {vl (rootOf l), rt}) :=
  isConnectedSet_union (isConnectedSet_image_left h) (isConnectedSet_pair (adj_vl_rt.2 rfl))
    (Finset.mem_image_of_mem _ hr) (by simp)

/-- A connected set of the right subtree containing its root, together with the root of the
node. -/
private theorem isConnectedSet_image_right_root {S : Finset (Vert r)} (h : IsConnectedSet r S)
    (hr : rootOf r ∈ S) : IsConnectedSet (.node l r) (S.image vr ∪ {vr (rootOf r), rt}) :=
  isConnectedSet_union (isConnectedSet_image_right h) (isConnectedSet_pair (adj_vr_rt.2 rfl))
    (Finset.mem_image_of_mem _ hr) (by simp)

end NodeConnected

/-! ### Extensions of partitions -/

section Ext

variable [DecidableEq α]

/-- An extension of a partition of the leaves: a vertex set for each block, containing the
block's leaves, connected, and disjoint for distinct blocks. -/
private def IsExt (t : PlaneTree α) (F : Finpartition (leafFinset t))
    (S : Finset α → Finset (Vert t)) : Prop :=
  (∀ B ∈ F.parts, ∀ a (ha : a ∈ leafFinset t), a ∈ B → leafVert t a ha ∈ S B) ∧
  (∀ B ∈ F.parts, IsConnectedSet t (S B)) ∧
  (∀ B ∈ F.parts, ∀ B' ∈ F.parts, B ≠ B' → Disjoint (S B) (S B'))

private theorem isConvexPartition_iff {t : PlaneTree α} {F : Finpartition (leafFinset t)} :
    IsConvexPartition t F ↔ ∃ S, IsExt t F S := by
  constructor
  · rintro ⟨S, h₁, h₂, h₃⟩
    classical
    refine ⟨fun B => if hB : B ∈ F.parts then S B hB else ∅, fun B hB a ha haB => ?_,
      fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
    · simp only [hB, ↓reduceDIte]
      exact h₁ B hB a ha haB
    · simp only [hB, ↓reduceDIte]
      exact h₂ B hB
    · simp only [hB, hB', ↓reduceDIte]
      exact h₃ B hB B' hB' hne
  · rintro ⟨S, h₁, h₂, h₃⟩
    exact ⟨fun B _ => S B, h₁, h₂, h₃⟩

/-- A block is open when some extension puts the root of the tree in the block's vertex set. -/
private def IsOpenBlock (t : PlaneTree α) (F : Finpartition (leafFinset t)) (B : Finset α) :
    Prop :=
  B ∈ F.parts ∧ ∃ S, IsExt t F S ∧ rootOf t ∈ S B

variable {l r : PlaneTree α}

private theorem leafVert_node_left {a : α} (ha : a ∈ leafFinset l)
    (h : a ∈ leafFinset (.node l r)) : leafVert (.node l r) a h = vl (leafVert l a ha) := by
  exact dite_eq_left ha

private theorem leafVert_node_right (hd : Disjoint (leafFinset l) (leafFinset r)) {a : α}
    (ha : a ∈ leafFinset r) (h : a ∈ leafFinset (.node l r)) :
    leafVert (.node l r) a h = vr (leafVert r a ha) := by
  exact dite_eq_right (Finset.disjoint_right.1 hd ha)

/-- The partition of the left leaves induced by a partition of the leaves of the node. -/
private def resL (F : Finpartition (leafFinset (.node l r))) : Finpartition (leafFinset l) :=
  F.restrict (b := leafFinset l) Finset.subset_union_left

/-- The partition of the right leaves induced by a partition of the leaves of the node. -/
private def resR (F : Finpartition (leafFinset (.node l r))) : Finpartition (leafFinset r) :=
  F.restrict (b := leafFinset r) Finset.subset_union_right

private theorem mem_resL {F : Finpartition (leafFinset (.node l r))} {B' : Finset α} :
    B' ∈ (resL F).parts ↔ B'.Nonempty ∧ ∃ B ∈ F.parts, B ∩ leafFinset l = B' := by
  change B' ∈ (F.parts.image (· ⊓ leafFinset l)).erase ⊥ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, ne_eq, Finset.bot_eq_empty,
    Finset.nonempty_iff_ne_empty]

private theorem mem_resR {F : Finpartition (leafFinset (.node l r))} {B' : Finset α} :
    B' ∈ (resR F).parts ↔ B'.Nonempty ∧ ∃ B ∈ F.parts, B ∩ leafFinset r = B' := by
  change B' ∈ (F.parts.image (· ⊓ leafFinset r)).erase ⊥ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, ne_eq, Finset.bot_eq_empty,
    Finset.nonempty_iff_ne_empty]

/-- The extension induced on the left subtree. -/
private noncomputable def extL (F : Finpartition (leafFinset (.node l r)))
    (S : Finset α → Finset (Vert (.node l r))) (B' : Finset α) : Finset (Vert l) :=
  (F.parts.filter (fun B => B ∩ leafFinset l = B')).biUnion (fun B => preL (S B))

/-- The extension induced on the right subtree. -/
private noncomputable def extR (F : Finpartition (leafFinset (.node l r)))
    (S : Finset α → Finset (Vert (.node l r))) (B' : Finset α) : Finset (Vert r) :=
  (F.parts.filter (fun B => B ∩ leafFinset r = B')).biUnion (fun B => preR (S B))

private theorem preL_subset_extL {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} {B : Finset α} (hB : B ∈ F.parts) :
    preL (S B) ⊆ extL F S (B ∩ leafFinset l) :=
  Finset.subset_biUnion_of_mem (fun B => preL (S B)) (Finset.mem_filter.2 ⟨hB, rfl⟩)

private theorem preR_subset_extR {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} {B : Finset α} (hB : B ∈ F.parts) :
    preR (S B) ⊆ extR F S (B ∩ leafFinset r) :=
  Finset.subset_biUnion_of_mem (fun B => preR (S B)) (Finset.mem_filter.2 ⟨hB, rfl⟩)

/-- Two blocks whose traces on a set share an element are equal. -/
private theorem eq_of_inter_eq {s : Finset α} {F : Finpartition s} {X B₁ B₂ B' : Finset α}
    (h₁ : B₁ ∈ F.parts) (h₂ : B₂ ∈ F.parts) (e₁ : B₁ ∩ X = B') (e₂ : B₂ ∩ X = B')
    (hne : B'.Nonempty) : B₁ = B₂ := by
  obtain ⟨c, hc⟩ := hne
  rw [← e₁] at hc
  have hc₂ : c ∈ B₂ ∩ X := e₂ ▸ e₁ ▸ hc
  exact F.eq_of_mem_parts h₁ h₂ (Finset.mem_inter.1 hc).1 (Finset.mem_inter.1 hc₂).1

private theorem isExt_resL {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} (hS : IsExt (.node l r) F S) :
    IsExt l (resL F) (extL F S) := by
  obtain ⟨h₁, h₂, h₃⟩ := hS
  refine ⟨fun B' hB' a ha haB => ?_, fun B' hB' => ?_, fun B₁' hB₁' B₂' hB₂' hne => ?_⟩
  · obtain ⟨-, B, hB, rfl⟩ := mem_resL.1 hB'
    apply preL_subset_extL hB
    rw [mem_preL, ← leafVert_node_left ha (Finset.mem_union_left _ ha)]
    exact h₁ B hB a _ (Finset.mem_inter.1 haB).1
  · obtain ⟨hne, -⟩ := mem_resL.1 hB'
    intro x hx y hy
    simp only [extL, Finset.mem_biUnion, Finset.mem_filter] at hx hy
    obtain ⟨B₁, ⟨hB₁, e₁⟩, hx⟩ := hx
    obtain ⟨B₂, ⟨hB₂, e₂⟩, hy⟩ := hy
    obtain rfl := eq_of_inter_eq hB₁ hB₂ e₁ e₂ hne
    have hpath := h₂ B₁ hB₁ (vl x) (mem_preL.1 hx) (vl y) (mem_preL.1 hy)
    rw [← e₁]
    exact hpath.proj_left.mono (preL_subset_extL hB₁)
  · rw [extL, extL, Finset.disjoint_biUnion_left]
    intro B₁ hB₁
    rw [Finset.disjoint_biUnion_right]
    intro B₂ hB₂
    simp only [Finset.mem_filter] at hB₁ hB₂
    have hB : B₁ ≠ B₂ := by
      rintro rfl
      exact hne (hB₁.2.symm.trans hB₂.2)
    have hd := h₃ B₁ hB₁.1 B₂ hB₂.1 hB
    rw [Finset.disjoint_left] at hd ⊢
    intro v hv hv'
    exact hd (mem_preL.1 hv) (mem_preL.1 hv')

private theorem isExt_resR (hd : Disjoint (leafFinset l) (leafFinset r))
    {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} (hS : IsExt (.node l r) F S) :
    IsExt r (resR F) (extR F S) := by
  obtain ⟨h₁, h₂, h₃⟩ := hS
  refine ⟨fun B' hB' a ha haB => ?_, fun B' hB' => ?_, fun B₁' hB₁' B₂' hB₂' hne => ?_⟩
  · obtain ⟨-, B, hB, rfl⟩ := mem_resR.1 hB'
    apply preR_subset_extR hB
    rw [mem_preR, ← leafVert_node_right hd ha (Finset.mem_union_right _ ha)]
    exact h₁ B hB a _ (Finset.mem_inter.1 haB).1
  · obtain ⟨hne, -⟩ := mem_resR.1 hB'
    intro x hx y hy
    simp only [extR, Finset.mem_biUnion, Finset.mem_filter] at hx hy
    obtain ⟨B₁, ⟨hB₁, e₁⟩, hx⟩ := hx
    obtain ⟨B₂, ⟨hB₂, e₂⟩, hy⟩ := hy
    obtain rfl := eq_of_inter_eq hB₁ hB₂ e₁ e₂ hne
    have hpath := h₂ B₁ hB₁ (vr x) (mem_preR.1 hx) (vr y) (mem_preR.1 hy)
    rw [← e₁]
    exact hpath.proj_right.mono (preR_subset_extR hB₁)
  · rw [extR, extR, Finset.disjoint_biUnion_left]
    intro B₁ hB₁
    rw [Finset.disjoint_biUnion_right]
    intro B₂ hB₂
    simp only [Finset.mem_filter] at hB₁ hB₂
    have hB : B₁ ≠ B₂ := by
      rintro rfl
      exact hne (hB₁.2.symm.trans hB₂.2)
    have hd := h₃ B₁ hB₁.1 B₂ hB₂.1 hB
    rw [Finset.disjoint_left] at hd ⊢
    intro v hv hv'
    exact hd (mem_preR.1 hv) (mem_preR.1 hv')

end Ext

/-! ### Combining and merging partitions of the two subtrees -/

section Constructions

variable [DecidableEq α] {l r : PlaneTree α}

/-- A block straddles the two subtrees when it has leaves in both. -/
private def Straddles (l r : PlaneTree α) (B : Finset α) : Prop :=
  (B ∩ leafFinset l).Nonempty ∧ (B ∩ leafFinset r).Nonempty

private theorem not_mem_of_mem_left (hd : Disjoint (leafFinset l) (leafFinset r)) {a : α}
    (ha : a ∈ leafFinset l) {FR : Finpartition (leafFinset r)} {t : Finset α}
    (ht : t ∈ FR.parts) : a ∉ t := fun hat =>
  Finset.disjoint_left.1 hd ha (FR.subset ht hat)

private theorem not_mem_of_mem_right (hd : Disjoint (leafFinset l) (leafFinset r)) {a : α}
    (ha : a ∈ leafFinset r) {FL : Finpartition (leafFinset l)} {t : Finset α}
    (ht : t ∈ FL.parts) : a ∉ t := fun hat =>
  Finset.disjoint_right.1 hd ha (FL.subset ht hat)

/-- The partition of the leaves of the node whose blocks are those of the two subtrees. -/
private def combine (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) (FR : Finpartition (leafFinset r)) :
    Finpartition (leafFinset (.node l r)) :=
  Finpartition.ofExistsUnique (FL.parts ∪ FR.parts)
    (fun p hp => by
      rcases Finset.mem_union.1 hp with hp | hp
      · exact (FL.subset hp).trans Finset.subset_union_left
      · exact (FR.subset hp).trans Finset.subset_union_right)
    (fun a ha => by
      rcases Finset.mem_union.1 ha with ha | ha
      · obtain ⟨t, ⟨ht, hat⟩, hu⟩ := FL.existsUnique_mem ha
        refine ⟨t, ⟨Finset.mem_union_left _ ht, hat⟩, fun t' ⟨ht', hat'⟩ => ?_⟩
        rcases Finset.mem_union.1 ht' with ht' | ht'
        · exact hu t' ⟨ht', hat'⟩
        · exact absurd hat' (not_mem_of_mem_left hd ha ht')
      · obtain ⟨t, ⟨ht, hat⟩, hu⟩ := FR.existsUnique_mem ha
        refine ⟨t, ⟨Finset.mem_union_right _ ht, hat⟩, fun t' ⟨ht', hat'⟩ => ?_⟩
        rcases Finset.mem_union.1 ht' with ht' | ht'
        · exact absurd hat' (not_mem_of_mem_right hd ha ht')
        · exact hu t' ⟨ht', hat'⟩)
    (fun h => by
      rcases Finset.mem_union.1 h with h | h
      · exact FL.empty_notMem_parts h
      · exact FR.empty_notMem_parts h)

private theorem combine_parts (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) (FR : Finpartition (leafFinset r)) :
    (combine hd FL FR).parts = FL.parts ∪ FR.parts := rfl

/-- The partition of the leaves of the node obtained from partitions of the two subtrees by
merging the block `B` of the left one with the block `C` of the right one. -/
private def merge (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) {B : Finset α} (hB : B ∈ FL.parts)
    (FR : Finpartition (leafFinset r)) {C : Finset α} (hC : C ∈ FR.parts) :
    Finpartition (leafFinset (.node l r)) :=
  Finpartition.ofExistsUnique (insert (B ∪ C) (FL.parts.erase B ∪ FR.parts.erase C))
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Finset.union_subset_union (FL.subset hB) (FR.subset hC)
      rcases Finset.mem_union.1 hp with hp | hp
      · exact (FL.subset (Finset.mem_of_mem_erase hp)).trans Finset.subset_union_left
      · exact (FR.subset (Finset.mem_of_mem_erase hp)).trans Finset.subset_union_right)
    (fun a ha => by
      rcases Finset.mem_union.1 ha with ha | ha
      · obtain ⟨t, ⟨ht, hat⟩, hu⟩ := FL.existsUnique_mem ha
        by_cases htB : t = B
        · subst htB
          refine ⟨t ∪ C, ⟨Finset.mem_insert_self _ _, Finset.mem_union_left _ hat⟩,
            fun t' ⟨ht', hat'⟩ => ?_⟩
          rcases Finset.mem_insert.1 ht' with ht' | ht'
          · exact ht'
          rcases Finset.mem_union.1 ht' with ht' | ht'
          · exact absurd (hu t' ⟨Finset.mem_of_mem_erase ht', hat'⟩) (Finset.ne_of_mem_erase ht')
          · exact absurd hat' (not_mem_of_mem_left hd ha (Finset.mem_of_mem_erase ht'))
        · refine ⟨t, ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_erase.2 ⟨htB, ht⟩)), hat⟩, fun t' ⟨ht', hat'⟩ => ?_⟩
          rcases Finset.mem_insert.1 ht' with rfl | ht'
          · rcases Finset.mem_union.1 hat' with haB | haC
            · exact absurd (hu B ⟨hB, haB⟩).symm htB
            · exact absurd haC (not_mem_of_mem_left hd ha hC)
          rcases Finset.mem_union.1 ht' with ht' | ht'
          · exact hu t' ⟨Finset.mem_of_mem_erase ht', hat'⟩
          · exact absurd hat' (not_mem_of_mem_left hd ha (Finset.mem_of_mem_erase ht'))
      · obtain ⟨t, ⟨ht, hat⟩, hu⟩ := FR.existsUnique_mem ha
        by_cases htC : t = C
        · subst htC
          refine ⟨B ∪ t, ⟨Finset.mem_insert_self _ _, Finset.mem_union_right _ hat⟩,
            fun t' ⟨ht', hat'⟩ => ?_⟩
          rcases Finset.mem_insert.1 ht' with ht' | ht'
          · exact ht'
          rcases Finset.mem_union.1 ht' with ht' | ht'
          · exact absurd hat' (not_mem_of_mem_right hd ha (Finset.mem_of_mem_erase ht'))
          · exact absurd (hu t' ⟨Finset.mem_of_mem_erase ht', hat'⟩) (Finset.ne_of_mem_erase ht')
        · refine ⟨t, ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_erase.2 ⟨htC, ht⟩)), hat⟩, fun t' ⟨ht', hat'⟩ => ?_⟩
          rcases Finset.mem_insert.1 ht' with rfl | ht'
          · rcases Finset.mem_union.1 hat' with haB | haC
            · exact absurd haB (not_mem_of_mem_right hd ha hB)
            · exact absurd (hu C ⟨hC, haC⟩).symm htC
          rcases Finset.mem_union.1 ht' with ht' | ht'
          · exact absurd hat' (not_mem_of_mem_right hd ha (Finset.mem_of_mem_erase ht'))
          · exact hu t' ⟨Finset.mem_of_mem_erase ht', hat'⟩)
    (fun h => by
      rcases Finset.mem_insert.1 h with h | h
      · obtain ⟨c, hc⟩ := FL.nonempty_of_mem_parts hB
        exact Finset.notMem_empty c (h ▸ Finset.mem_union_left _ hc)
      rcases Finset.mem_union.1 h with h | h
      · exact FL.empty_notMem_parts (Finset.mem_of_mem_erase h)
      · exact FR.empty_notMem_parts (Finset.mem_of_mem_erase h))

private theorem merge_parts (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) {B : Finset α} (hB : B ∈ FL.parts)
    (FR : Finpartition (leafFinset r)) {C : Finset α} (hC : C ∈ FR.parts) :
    (merge hd FL hB FR hC).parts = insert (B ∪ C) (FL.parts.erase B ∪ FR.parts.erase C) := rfl

end Constructions

section RoundTrip

variable [DecidableEq α] {l r : PlaneTree α} (hd : Disjoint (leafFinset l) (leafFinset r))
include hd

omit hd in
private theorem inter_eq_self_of_subset {X Y : Finset α} (h : X ⊆ Y) : X ∩ Y = X :=
  Finset.inter_eq_left.2 h

private theorem inter_left_eq_empty {X : Finset α} (h : X ⊆ leafFinset r) :
    X ∩ leafFinset l = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (hd.symm.mono_left h)

private theorem inter_right_eq_empty {X : Finset α} (h : X ⊆ leafFinset l) :
    X ∩ leafFinset r = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left h)

private theorem union_inter_left {B C : Finset α} (hB : B ⊆ leafFinset l)
    (hC : C ⊆ leafFinset r) : (B ∪ C) ∩ leafFinset l = B := by
  rw [Finset.union_inter_distrib_right, inter_eq_self_of_subset hB, inter_left_eq_empty hd hC,
    Finset.union_empty]

private theorem union_inter_right {B C : Finset α} (hB : B ⊆ leafFinset l)
    (hC : C ⊆ leafFinset r) : (B ∪ C) ∩ leafFinset r = C := by
  rw [Finset.union_inter_distrib_right, inter_eq_self_of_subset hC,
    inter_right_eq_empty hd hB, Finset.empty_union]

private theorem resL_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) : resL (combine hd FL FR) = FL := by
  ext B'
  rw [mem_resL, combine_parts]
  constructor
  · rintro ⟨hne, B, hB, rfl⟩
    rcases Finset.mem_union.1 hB with hB | hB
    · rwa [inter_eq_self_of_subset (FL.subset hB)]
    · rw [inter_left_eq_empty hd (FR.subset hB)] at hne
      exact absurd hne Finset.not_nonempty_empty
  · intro hB'
    exact ⟨FL.nonempty_of_mem_parts hB', B', Finset.mem_union_left _ hB',
      inter_eq_self_of_subset (FL.subset hB')⟩

private theorem resR_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) : resR (combine hd FL FR) = FR := by
  ext B'
  rw [mem_resR, combine_parts]
  constructor
  · rintro ⟨hne, B, hB, rfl⟩
    rcases Finset.mem_union.1 hB with hB | hB
    · rw [inter_right_eq_empty hd (FL.subset hB)] at hne
      exact absurd hne Finset.not_nonempty_empty
    · rwa [inter_eq_self_of_subset (FR.subset hB)]
  · intro hB'
    exact ⟨FR.nonempty_of_mem_parts hB', B', Finset.mem_union_right _ hB',
      inter_eq_self_of_subset (FR.subset hB')⟩

private theorem resL_merge (FL : Finpartition (leafFinset l)) {B : Finset α}
    (hB : B ∈ FL.parts) (FR : Finpartition (leafFinset r)) {C : Finset α}
    (hC : C ∈ FR.parts) : resL (merge hd FL hB FR hC) = FL := by
  ext B'
  rw [mem_resL, merge_parts]
  constructor
  · rintro ⟨hne, X, hX, rfl⟩
    rcases Finset.mem_insert.1 hX with rfl | hX
    · rwa [union_inter_left hd (FL.subset hB) (FR.subset hC)]
    rcases Finset.mem_union.1 hX with hX | hX
    · rw [inter_eq_self_of_subset (FL.subset (Finset.mem_of_mem_erase hX))]
      exact Finset.mem_of_mem_erase hX
    · rw [inter_left_eq_empty hd (FR.subset (Finset.mem_of_mem_erase hX))] at hne
      exact absurd hne Finset.not_nonempty_empty
  · intro hB'
    refine ⟨FL.nonempty_of_mem_parts hB', ?_⟩
    by_cases h : B' = B
    · subst h
      exact ⟨B' ∪ C, Finset.mem_insert_self _ _,
        union_inter_left hd (FL.subset hB) (FR.subset hC)⟩
    · exact ⟨B', Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_erase.2 ⟨h, hB'⟩)), inter_eq_self_of_subset (FL.subset hB')⟩

private theorem resR_merge (FL : Finpartition (leafFinset l)) {B : Finset α}
    (hB : B ∈ FL.parts) (FR : Finpartition (leafFinset r)) {C : Finset α}
    (hC : C ∈ FR.parts) : resR (merge hd FL hB FR hC) = FR := by
  ext C'
  rw [mem_resR, merge_parts]
  constructor
  · rintro ⟨hne, X, hX, rfl⟩
    rcases Finset.mem_insert.1 hX with rfl | hX
    · rwa [union_inter_right hd (FL.subset hB) (FR.subset hC)]
    rcases Finset.mem_union.1 hX with hX | hX
    · rw [inter_right_eq_empty hd (FL.subset (Finset.mem_of_mem_erase hX))] at hne
      exact absurd hne Finset.not_nonempty_empty
    · rw [inter_eq_self_of_subset (FR.subset (Finset.mem_of_mem_erase hX))]
      exact Finset.mem_of_mem_erase hX
  · intro hC'
    refine ⟨FR.nonempty_of_mem_parts hC', ?_⟩
    by_cases h : C' = C
    · subst h
      exact ⟨B ∪ C', Finset.mem_insert_self _ _,
        union_inter_right hd (FL.subset hB) (FR.subset hC)⟩
    · exact ⟨C', Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_erase.2 ⟨h, hC'⟩)), inter_eq_self_of_subset (FR.subset hC')⟩

private theorem disjoint_parts (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) : Disjoint FL.parts FR.parts := by
  rw [Finset.disjoint_left]
  intro X hXL hXR
  obtain ⟨c, hc⟩ := FL.nonempty_of_mem_parts hXL
  exact Finset.disjoint_left.1 hd (FL.subset hXL hc) (FR.subset hXR hc)

private theorem card_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) :
    (combine hd FL FR).parts.card = FL.parts.card + FR.parts.card := by
  rw [combine_parts, Finset.card_union_of_disjoint (disjoint_parts hd FL FR)]

private theorem card_merge (FL : Finpartition (leafFinset l)) {B : Finset α}
    (hB : B ∈ FL.parts) (FR : Finpartition (leafFinset r)) {C : Finset α}
    (hC : C ∈ FR.parts) :
    (merge hd FL hB FR hC).parts.card + 1 = FL.parts.card + FR.parts.card := by
  have hnot : B ∪ C ∉ FL.parts.erase B ∪ FR.parts.erase C := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨c, hc⟩ := FR.nonempty_of_mem_parts hC
      exact Finset.disjoint_left.1 hd
        (FL.subset (Finset.mem_of_mem_erase h) (Finset.mem_union_right _ hc)) (FR.subset hC hc)
    · obtain ⟨c, hc⟩ := FL.nonempty_of_mem_parts hB
      exact Finset.disjoint_left.1 hd (FL.subset hB hc)
        (FR.subset (Finset.mem_of_mem_erase h) (Finset.mem_union_left _ hc))
  have hdisj : Disjoint (FL.parts.erase B) (FR.parts.erase C) :=
    (disjoint_parts hd FL FR).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  rw [merge_parts, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
    Finset.card_erase_of_mem hB, Finset.card_erase_of_mem hC]
  have h₁ := Finset.card_pos.2 ⟨B, hB⟩
  have h₂ := Finset.card_pos.2 ⟨C, hC⟩
  omega

omit hd in
/-- A nonempty block of the node that does not straddle lies on one side. -/
private theorem subset_or_subset {X : Finset α} (hX : X ⊆ leafFinset (.node l r))
    (h : ¬Straddles l r X) :
    X ∩ leafFinset r = ∅ ∧ X ⊆ leafFinset l ∨ X ∩ leafFinset l = ∅ ∧ X ⊆ leafFinset r := by
  simp only [Straddles, not_and, Finset.not_nonempty_iff_eq_empty] at h
  by_cases hL : (X ∩ leafFinset l).Nonempty
  · have hR := h hL
    refine Or.inl ⟨hR, fun x hx => ?_⟩
    rcases Finset.mem_union.1 (hX hx) with h' | h'
    · exact h'
    · exact absurd (Finset.mem_inter.2 ⟨hx, h'⟩) (hR ▸ Finset.notMem_empty x)
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    refine Or.inr ⟨hL, fun x hx => ?_⟩
    rcases Finset.mem_union.1 (hX hx) with h' | h'
    · exact absurd (Finset.mem_inter.2 ⟨hx, h'⟩) (hL ▸ Finset.notMem_empty x)
    · exact h'

/-- A partition of the leaves of the node with no straddling block is the combination of its
restrictions. -/
private theorem combine_res {F : Finpartition (leafFinset (.node l r))}
    (hF : ∀ B ∈ F.parts, ¬Straddles l r B) : combine hd (resL F) (resR F) = F := by
  ext X
  rw [combine_parts, Finset.mem_union, mem_resL, mem_resR]
  constructor
  · rintro (⟨hne, B, hB, rfl⟩ | ⟨hne, B, hB, rfl⟩)
    · rcases subset_or_subset (F.subset hB) (hF B hB) with ⟨-, h⟩ | ⟨h, -⟩
      · rwa [inter_eq_self_of_subset h]
      · exact absurd hne (h ▸ Finset.not_nonempty_empty)
    · rcases subset_or_subset (F.subset hB) (hF B hB) with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd hne (h ▸ Finset.not_nonempty_empty)
      · rwa [inter_eq_self_of_subset h]
  · intro hX
    rcases subset_or_subset (F.subset hX) (hF X hX) with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl ⟨F.nonempty_of_mem_parts hX, X, hX, inter_eq_self_of_subset h⟩
    · exact Or.inr ⟨F.nonempty_of_mem_parts hX, X, hX, inter_eq_self_of_subset h⟩

omit hd in
private theorem mem_resL_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {D : Finset α} (hD : D ∈ F.parts) (hst : Straddles l r D) :
    D ∩ leafFinset l ∈ (resL F).parts :=
  mem_resL.2 ⟨hst.1, D, hD, rfl⟩

omit hd in
private theorem mem_resR_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {D : Finset α} (hD : D ∈ F.parts) (hst : Straddles l r D) :
    D ∩ leafFinset r ∈ (resR F).parts :=
  mem_resR.2 ⟨hst.2, D, hD, rfl⟩

/-- A partition of the leaves of the node with a unique straddling block `D` is obtained from
its restrictions by merging the traces of `D`. -/
private theorem merge_res {F : Finpartition (leafFinset (.node l r))} {D : Finset α}
    (hD : D ∈ F.parts) (hst : Straddles l r D)
    (hu : ∀ B ∈ F.parts, Straddles l r B → B = D) :
    merge hd (resL F) (mem_resL_of_straddles hD hst) (resR F)
      (mem_resR_of_straddles hD hst) = F := by
  have hDD : D ∩ leafFinset l ∪ D ∩ leafFinset r = D := by
    rw [← Finset.inter_union_distrib_left]
    exact inter_eq_self_of_subset (F.subset hD)
  -- a block of `F` sharing an element with a trace of `D` is `D`
  have hsame : ∀ X ∈ F.parts, ∀ Y, (X ∩ Y).Nonempty → X ∩ Y ⊆ D → X = D := by
    intro X hX Y hne hsub
    obtain ⟨c, hc⟩ := hne
    exact F.eq_of_mem_parts hX hD (Finset.mem_inter.1 hc).1 (hsub hc)
  ext X
  rw [merge_parts, hDD, Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
    mem_resL, mem_resR]
  constructor
  · rintro (rfl | ⟨hne', hne, B, hB, rfl⟩ | ⟨hne', hne, B, hB, rfl⟩)
    · exact hD
    · have hBD : B ≠ D := by
        rintro rfl
        exact hne' rfl
      rcases subset_or_subset (F.subset hB) (fun h => hBD (hu B hB h)) with ⟨-, h⟩ | ⟨h, -⟩
      · rwa [inter_eq_self_of_subset h]
      · exact absurd hne (h ▸ Finset.not_nonempty_empty)
    · have hBD : B ≠ D := by
        rintro rfl
        exact hne' rfl
      rcases subset_or_subset (F.subset hB) (fun h => hBD (hu B hB h)) with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd hne (h ▸ Finset.not_nonempty_empty)
      · rwa [inter_eq_self_of_subset h]
  · intro hX
    by_cases hXD : X = D
    · exact Or.inl hXD
    right
    rcases subset_or_subset (F.subset hX) (fun h => hXD (hu X hX h)) with ⟨-, h⟩ | ⟨-, h⟩
    · refine Or.inl ⟨fun he => hXD ?_, F.nonempty_of_mem_parts hX, X, hX,
        inter_eq_self_of_subset h⟩
      refine hsame X hX X ?_ ?_
      · rw [Finset.inter_self]
        exact F.nonempty_of_mem_parts hX
      · rw [Finset.inter_self, he]
        exact Finset.inter_subset_left
    · refine Or.inr ⟨fun he => hXD ?_, F.nonempty_of_mem_parts hX, X, hX,
        inter_eq_self_of_subset h⟩
      refine hsame X hX X ?_ ?_
      · rw [Finset.inter_self]
        exact F.nonempty_of_mem_parts hX
      · rw [Finset.inter_self, he]
        exact Finset.inter_subset_left

end RoundTrip

/-! ### Extensions of combined, merged and restricted partitions -/

section Transfer

variable [DecidableEq α] {l r : PlaneTree α} (hd : Disjoint (leafFinset l) (leafFinset r))
include hd

omit [DecidableEq α] hd in
private theorem rt_not_mem_image_vl {S : Finset (Vert l)} :
    (rt : Vert (.node l r)) ∉ S.image vl := by
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun v _ h => rt_ne_vl h.symm

omit [DecidableEq α] hd in
private theorem rt_not_mem_image_vr {S : Finset (Vert r)} :
    (rt : Vert (.node l r)) ∉ S.image vr := by
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun v _ h => rt_ne_vr h.symm

omit [DecidableEq α] hd in
private theorem disjoint_image_vl_vr {S : Finset (Vert l)} {T : Finset (Vert r)} :
    Disjoint (S.image vl : Finset (Vert (.node l r))) (T.image vr) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hx'
  exact vl_ne_vr hw.symm

/-- The extension of a combination: the images of the extensions of the two sides. -/
private noncomputable def combExt (FL : Finpartition (leafFinset l))
    (SL : Finset α → Finset (Vert l)) (SR : Finset α → Finset (Vert r)) (X : Finset α) :
    Finset (Vert (.node l r)) :=
  if X ∈ FL.parts then (SL X).image vl else (SR X).image vr

private theorem isExt_combine {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {SL : Finset α → Finset (Vert l)}
    {SR : Finset α → Finset (Vert r)} (hL : IsExt l FL SL) (hR : IsExt r FR SR) :
    IsExt (.node l r) (combine hd FL FR) (combExt FL SL SR) := by
  have hFR : ∀ X ∈ FR.parts, X ∉ FL.parts := fun X hX hX' =>
    Finset.disjoint_left.1 (disjoint_parts hd FL FR) hX' hX
  refine ⟨fun X hX a ha haX => ?_, fun X hX => ?_, fun X hX Y hY hne => ?_⟩
  · rcases Finset.mem_union.1 hX with hX | hX
    · have haL := FL.subset hX haX
      rw [combExt, ite_eq_left hX, leafVert_node_left haL, vl_injective.mem_finset_image]
      exact hL.1 X hX a haL haX
    · have haR := FR.subset hX haX
      rw [combExt, ite_eq_right (hFR X hX), leafVert_node_right hd haR,
        vr_injective.mem_finset_image]
      exact hR.1 X hX a haR haX
  · rcases Finset.mem_union.1 hX with hX | hX
    · rw [combExt, ite_eq_left hX]
      exact isConnectedSet_image_left (hL.2.1 X hX)
    · rw [combExt, ite_eq_right (hFR X hX)]
      exact isConnectedSet_image_right (hR.2.1 X hX)
  · rcases Finset.mem_union.1 hX with hX | hX <;> rcases Finset.mem_union.1 hY with hY | hY
    · rw [combExt, combExt, ite_eq_left hX, ite_eq_left hY]
      exact (Finset.disjoint_image vl_injective).2 (hL.2.2 X hX Y hY hne)
    · rw [combExt, combExt, ite_eq_left hX, ite_eq_right (hFR Y hY)]
      exact disjoint_image_vl_vr
    · rw [combExt, combExt, ite_eq_right (hFR X hX), ite_eq_left hY]
      exact disjoint_image_vl_vr.symm
    · rw [combExt, combExt, ite_eq_right (hFR X hX), ite_eq_right (hFR Y hY)]
      exact (Finset.disjoint_image vr_injective).2 (hR.2.2 X hX Y hY hne)

/-- Combining a partition with an open block `D` on the left with a convex partition on the
right gives a partition in which `D` is open. -/
private theorem isOpenBlock_combine_left {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {D : Finset α} (hD : IsOpenBlock l FL D)
    (hR : IsConvexPartition r FR) : IsOpenBlock (.node l r) (combine hd FL FR) D := by
  obtain ⟨hDL, SL, hL, hroot⟩ := hD
  obtain ⟨SR, hR⟩ := isConvexPartition_iff.1 hR
  have hE := isExt_combine hd hL hR
  have hSD : combExt FL SL SR D = (SL D).image vl := ite_eq_left hDL
  have hvl : (vl (rootOf l) : Vert (.node l r)) ∈ combExt FL SL SR D := by
    rw [hSD, vl_injective.mem_finset_image]
    exact hroot
  refine ⟨Finset.mem_union_left _ hDL,
    fun X => combExt FL SL SR X ∪ if X = D then {vl (rootOf l), rt} else ∅,
    ⟨fun X hX a ha haX => Finset.mem_union_left _ (hE.1 X hX a ha haX), fun X hX => ?_,
      fun X hX Y hY hne => ?_⟩, ?_⟩
  · dsimp only
    by_cases hXD : X = D
    · subst hXD
      rw [ite_eq_left rfl]
      exact isConnectedSet_union (hE.2.1 X hX) (isConnectedSet_pair (adj_vl_rt.2 rfl)) hvl
        (by simp)
    · rw [ite_eq_right hXD, Finset.union_empty]
      exact hE.2.1 X hX
  · have hpair : ∀ Z ∈ (combine hd FL FR).parts, Z ≠ D →
        Disjoint ({vl (rootOf l), rt} : Finset (Vert (.node l r))) (combExt FL SL SR Z) := by
      intro Z hZ hZD
      have hdZ := hE.2.2 D (Finset.mem_union_left _ hDL) Z hZ hZD.symm
      rw [Finset.disjoint_left]
      intro x hx hxZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.disjoint_left.1 hdZ hvl hxZ
      · unfold combExt at hxZ
        split_ifs at hxZ
        · exact rt_not_mem_image_vl hxZ
        · exact rt_not_mem_image_vr hxZ
    dsimp only
    by_cases hXD : X = D <;> by_cases hYD : Y = D
    · exact absurd (hXD.trans hYD.symm) hne
    · subst hXD
      rw [ite_eq_left rfl, ite_eq_right hYD, Finset.union_empty]
      exact Finset.disjoint_union_left.2 ⟨hE.2.2 X hX Y hY hne, hpair Y hY hYD⟩
    · subst hYD
      rw [ite_eq_right hXD, ite_eq_left rfl, Finset.union_empty]
      exact Finset.disjoint_union_right.2 ⟨hE.2.2 X hX Y hY hne, (hpair X hX hXD).symm⟩
    · rw [ite_eq_right hXD, ite_eq_right hYD, Finset.union_empty, Finset.union_empty]
      exact hE.2.2 X hX Y hY hne
  · dsimp only
    rw [ite_eq_left rfl]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Combining a convex partition on the left with a partition with an open block `D` on the
right gives a partition in which `D` is open. -/
private theorem isOpenBlock_combine_right {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {D : Finset α} (hL : IsConvexPartition l FL)
    (hD : IsOpenBlock r FR D) : IsOpenBlock (.node l r) (combine hd FL FR) D := by
  obtain ⟨hDR, SR, hR, hroot⟩ := hD
  obtain ⟨SL, hL⟩ := isConvexPartition_iff.1 hL
  have hE := isExt_combine hd hL hR
  have hDL : D ∉ FL.parts := fun h =>
    Finset.disjoint_left.1 (disjoint_parts hd FL FR) h hDR
  have hSD : combExt FL SL SR D = (SR D).image vr := ite_eq_right hDL
  have hvr : (vr (rootOf r) : Vert (.node l r)) ∈ combExt FL SL SR D := by
    rw [hSD, vr_injective.mem_finset_image]
    exact hroot
  refine ⟨Finset.mem_union_right _ hDR,
    fun X => combExt FL SL SR X ∪ if X = D then {vr (rootOf r), rt} else ∅,
    ⟨fun X hX a ha haX => Finset.mem_union_left _ (hE.1 X hX a ha haX), fun X hX => ?_,
      fun X hX Y hY hne => ?_⟩, ?_⟩
  · dsimp only
    by_cases hXD : X = D
    · subst hXD
      rw [ite_eq_left rfl]
      exact isConnectedSet_union (hE.2.1 X hX) (isConnectedSet_pair (adj_vr_rt.2 rfl)) hvr
        (by simp)
    · rw [ite_eq_right hXD, Finset.union_empty]
      exact hE.2.1 X hX
  · have hpair : ∀ Z ∈ (combine hd FL FR).parts, Z ≠ D →
        Disjoint ({vr (rootOf r), rt} : Finset (Vert (.node l r))) (combExt FL SL SR Z) := by
      intro Z hZ hZD
      have hdZ := hE.2.2 D (Finset.mem_union_right _ hDR) Z hZ hZD.symm
      rw [Finset.disjoint_left]
      intro x hx hxZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.disjoint_left.1 hdZ hvr hxZ
      · unfold combExt at hxZ
        split_ifs at hxZ
        · exact rt_not_mem_image_vl hxZ
        · exact rt_not_mem_image_vr hxZ
    dsimp only
    by_cases hXD : X = D <;> by_cases hYD : Y = D
    · exact absurd (hXD.trans hYD.symm) hne
    · subst hXD
      rw [ite_eq_left rfl, ite_eq_right hYD, Finset.union_empty]
      exact Finset.disjoint_union_left.2 ⟨hE.2.2 X hX Y hY hne, hpair Y hY hYD⟩
    · subst hYD
      rw [ite_eq_right hXD, ite_eq_left rfl, Finset.union_empty]
      exact Finset.disjoint_union_right.2 ⟨hE.2.2 X hX Y hY hne, (hpair X hX hXD).symm⟩
    · rw [ite_eq_right hXD, ite_eq_right hYD, Finset.union_empty, Finset.union_empty]
      exact hE.2.2 X hX Y hY hne
  · dsimp only
    rw [ite_eq_left rfl]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Merging an open block of the left with an open block of the right gives a convex
partition. -/
private theorem isConvexPartition_merge {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {B C : Finset α} (hB : IsOpenBlock l FL B)
    (hC : IsOpenBlock r FR C) : IsConvexPartition (.node l r) (merge hd FL hB.1 FR hC.1) := by
  obtain ⟨hBL, SL, hL, hrl⟩ := hB
  obtain ⟨hCR, SR, hR, hrr⟩ := hC
  have hE := isExt_combine hd hL hR
  have hFR : ∀ X ∈ FR.parts, X ∉ FL.parts := fun X hX hX' =>
    Finset.disjoint_left.1 (disjoint_parts hd FL FR) hX' hX
  -- the vertex set of the merged block
  set SM : Finset (Vert (.node l r)) :=
    ((SL B).image vl ∪ {vl (rootOf l), rt}) ∪ ((SR C).image vr ∪ {vr (rootOf r), rt}) with hSM
  have hnot : B ∪ C ∉ FL.parts.erase B ∪ FR.parts.erase C := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨c, hc⟩ := FR.nonempty_of_mem_parts hCR
      exact Finset.disjoint_left.1 hd
        (FL.subset (Finset.mem_of_mem_erase h) (Finset.mem_union_right _ hc)) (FR.subset hCR hc)
    · obtain ⟨c, hc⟩ := FL.nonempty_of_mem_parts hBL
      exact Finset.disjoint_left.1 hd (FL.subset hBL hc)
        (FR.subset (Finset.mem_of_mem_erase h) (Finset.mem_union_left _ hc))
  -- the other blocks are blocks of the combination, and their vertex sets avoid `SM`
  have hother : ∀ Y ∈ FL.parts.erase B ∪ FR.parts.erase C,
      Y ∈ (combine hd FL FR).parts ∧ Disjoint SM (combExt FL SL SR Y) := by
    intro Y hY
    rcases Finset.mem_union.1 hY with hY | hY
    · obtain ⟨hYB, hYL⟩ := Finset.mem_erase.1 hY
      refine ⟨Finset.mem_union_left _ hYL, ?_⟩
      rw [combExt, ite_eq_left hYL, Finset.disjoint_left]
      intro x hx hxY
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxY
      have hdBY := hL.2.2 B hBL Y hYL (Ne.symm hYB)
      simp only [hSM, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (hx | hx | hx) | (hx | hx | hx)
      · rw [vl_injective.mem_finset_image] at hx
        exact Finset.disjoint_left.1 hdBY hx hy
      · rw [vl_injective hx] at hy
        exact Finset.disjoint_left.1 hdBY hrl hy
      · exact rt_ne_vl hx.symm
      · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hx
        exact vl_ne_vr hw.symm
      · exact vl_ne_vr hx
      · exact rt_ne_vl hx.symm
    · obtain ⟨hYC, hYR⟩ := Finset.mem_erase.1 hY
      refine ⟨Finset.mem_union_right _ hYR, ?_⟩
      rw [combExt, ite_eq_right (hFR Y hYR), Finset.disjoint_left]
      intro x hx hxY
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxY
      have hdCY := hR.2.2 C hCR Y hYR (Ne.symm hYC)
      simp only [hSM, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (hx | hx | hx) | (hx | hx | hx)
      · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hx
        exact vl_ne_vr hw
      · exact vl_ne_vr hx.symm
      · exact rt_ne_vr hx.symm
      · rw [vr_injective.mem_finset_image] at hx
        exact Finset.disjoint_left.1 hdCY hx hy
      · rw [vr_injective hx] at hy
        exact Finset.disjoint_left.1 hdCY hrr hy
      · exact rt_ne_vr hx.symm
  rw [isConvexPartition_iff]
  refine ⟨fun X => if X = B ∪ C then SM else combExt FL SL SR X,
    fun X hX a ha haX => ?_, fun X hX => ?_, fun X hX Y hY hne => ?_⟩
  · dsimp only
    rcases Finset.mem_insert.1 hX with rfl | hX'
    · rw [ite_eq_left rfl]
      rcases Finset.mem_union.1 haX with haB | haC
      · have haL := FL.subset hBL haB
        rw [leafVert_node_left haL]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (vl_injective.mem_finset_image.2 (hL.1 B hBL a haL haB)))
      · have haR := FR.subset hCR haC
        rw [leafVert_node_right hd haR]
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (vr_injective.mem_finset_image.2 (hR.1 C hCR a haR haC)))
    · rw [ite_eq_right (fun h : X = B ∪ C => hnot (h ▸ hX'))]
      exact hE.1 X (hother X hX').1 a ha haX
  · dsimp only
    rcases Finset.mem_insert.1 hX with rfl | hX'
    · rw [ite_eq_left rfl]
      exact isConnectedSet_union (isConnectedSet_image_left_root (hL.2.1 B hBL) hrl)
        (isConnectedSet_image_right_root (hR.2.1 C hCR) hrr)
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · rw [ite_eq_right (fun h : X = B ∪ C => hnot (h ▸ hX'))]
      exact hE.2.1 X (hother X hX').1
  · dsimp only
    rcases Finset.mem_insert.1 hX with rfl | hX' <;> rcases Finset.mem_insert.1 hY with rfl | hY'
    · exact absurd rfl hne
    · rw [ite_eq_left rfl, ite_eq_right (fun h : Y = B ∪ C => hnot (h ▸ hY'))]
      exact (hother Y hY').2
    · rw [ite_eq_right (fun h : X = B ∪ C => hnot (h ▸ hX')), ite_eq_left rfl]
      exact (hother X hX').2.symm
    · rw [ite_eq_right (fun h : X = B ∪ C => hnot (h ▸ hX')),
        ite_eq_right (fun h : Y = B ∪ C => hnot (h ▸ hY'))]
      exact hE.2.2 X (hother X hX').1 Y (hother Y hY').1 hne

/-- A straddling block of a convex partition of the node contains, in every extension, the
root of the node and the roots of both subtrees. -/
private theorem straddles_mem {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} (hS : IsExt (.node l r) F S) {B : Finset α}
    (hB : B ∈ F.parts) (hst : Straddles l r B) :
    rt ∈ S B ∧ rootOf l ∈ preL (S B) ∧ rootOf r ∈ preR (S B) := by
  obtain ⟨a, ha⟩ := hst.1
  obtain ⟨c, hc⟩ := hst.2
  have haL := (Finset.mem_inter.1 ha).2
  have hcR := (Finset.mem_inter.1 hc).2
  have h₁ := hS.1 B hB a (Finset.mem_union_left _ haL) (Finset.mem_inter.1 ha).1
  rw [leafVert_node_left haL (Finset.mem_union_left _ haL)] at h₁
  have h₂ := hS.1 B hB c (Finset.mem_union_right _ hcR) (Finset.mem_inter.1 hc).1
  rw [leafVert_node_right hd hcR (Finset.mem_union_right _ hcR)] at h₂
  exact (hS.2.1 B hB _ h₁ _ h₂).straddle

/-- A convex partition of the node has at most one straddling block. -/
private theorem straddles_unique {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} (hS : IsExt (.node l r) F S) {B B' : Finset α}
    (hB : B ∈ F.parts) (hB' : B' ∈ F.parts) (hst : Straddles l r B)
    (hst' : Straddles l r B') : B = B' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hS.2.2 B hB B' hB' hne) (straddles_mem hd hS hB hst).1
    (straddles_mem hd hS hB' hst').1

private theorem isOpenBlock_resL_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} (hS : IsExt (.node l r) F S) {D : Finset α}
    (hD : D ∈ F.parts) (hst : Straddles l r D) :
    IsOpenBlock l (resL F) (D ∩ leafFinset l) :=
  ⟨mem_resL_of_straddles hD hst, extL F S, isExt_resL hS,
    preL_subset_extL hD (straddles_mem hd hS hD hst).2.1⟩

private theorem isOpenBlock_resR_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} (hS : IsExt (.node l r) F S) {D : Finset α}
    (hD : D ∈ F.parts) (hst : Straddles l r D) :
    IsOpenBlock r (resR F) (D ∩ leafFinset r) :=
  ⟨mem_resR_of_straddles hD hst, extR F S, isExt_resR hd hS,
    preR_subset_extR hD (straddles_mem hd hS hD hst).2.2⟩

/-- An open block of the node lying in the left leaves: no block straddles, and the block is
open in the restriction to the left. -/
private theorem of_isOpenBlock_left {F : Finpartition (leafFinset (.node l r))} {D : Finset α}
    (hD : IsOpenBlock (.node l r) F D) (hDL : D ⊆ leafFinset l) :
    (∀ B ∈ F.parts, ¬Straddles l r B) ∧ IsOpenBlock l (resL F) D := by
  obtain ⟨hDF, S, hS, hroot⟩ := hD
  have hDst : ¬Straddles l r D := fun h => by
    have := h.2
    rw [inter_right_eq_empty hd hDL] at this
    exact Finset.not_nonempty_empty this
  refine ⟨fun B hB hst => ?_, ?_⟩
  · have hBD : B ≠ D := fun h => hDst (h ▸ hst)
    exact Finset.disjoint_left.1 (hS.2.2 B hB D hDF hBD) (straddles_mem hd hS hB hst).1 hroot
  · obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hDF
    have haL := hDL ha
    have h₁ := hS.1 D hDF a (Finset.mem_union_left _ haL) ha
    rw [leafVert_node_left haL (Finset.mem_union_left _ haL)] at h₁
    have hrl : rootOf l ∈ preL (S D) := (hS.2.1 D hDF rt hroot _ h₁).root_left
    have hDD : D ∩ leafFinset l = D := inter_eq_self_of_subset hDL
    refine ⟨mem_resL.2 ⟨F.nonempty_of_mem_parts hDF, D, hDF, hDD⟩, extL F S, isExt_resL hS, ?_⟩
    have := preL_subset_extL (S := S) hDF
    rw [hDD] at this
    exact this hrl

/-- An open block of the node lying in the right leaves: no block straddles, and the block is
open in the restriction to the right. -/
private theorem of_isOpenBlock_right {F : Finpartition (leafFinset (.node l r))} {D : Finset α}
    (hD : IsOpenBlock (.node l r) F D) (hDR : D ⊆ leafFinset r) :
    (∀ B ∈ F.parts, ¬Straddles l r B) ∧ IsOpenBlock r (resR F) D := by
  obtain ⟨hDF, S, hS, hroot⟩ := hD
  have hDst : ¬Straddles l r D := fun h => by
    have := h.1
    rw [inter_left_eq_empty hd hDR] at this
    exact Finset.not_nonempty_empty this
  refine ⟨fun B hB hst => ?_, ?_⟩
  · have hBD : B ≠ D := fun h => hDst (h ▸ hst)
    exact Finset.disjoint_left.1 (hS.2.2 B hB D hDF hBD) (straddles_mem hd hS hB hst).1 hroot
  · obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hDF
    have haR := hDR ha
    have h₁ := hS.1 D hDF a (Finset.mem_union_right _ haR) ha
    rw [leafVert_node_right hd haR (Finset.mem_union_right _ haR)] at h₁
    have hrr : rootOf r ∈ preR (S D) := (hS.2.1 D hDF rt hroot _ h₁).root_right
    have hDD : D ∩ leafFinset r = D := inter_eq_self_of_subset hDR
    refine ⟨mem_resR.2 ⟨F.nonempty_of_mem_parts hDF, D, hDF, hDD⟩, extR F S,
      isExt_resR hd hS, ?_⟩
    have := preR_subset_extR (S := S) hDF
    rw [hDD] at this
    exact this hrr

/-- A straddling block of a convex partition of the node is open. -/
private theorem isOpenBlock_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {D : Finset α} (hF : IsConvexPartition (.node l r) F) (hD : D ∈ F.parts)
    (hst : Straddles l r D) : IsOpenBlock (.node l r) F D := by
  obtain ⟨S, hS⟩ := isConvexPartition_iff.1 hF
  exact ⟨hD, S, hS, (straddles_mem hd hS hD hst).1⟩

end Transfer

/-! ### Generating polynomials -/

section Count

open Polynomial

variable [DecidableEq α]

open Classical in
/-- The generating polynomial of the convex partitions of the leaves, by number of blocks. -/
private noncomputable def convPoly (t : PlaneTree α) : ℕ[X] :=
  ∑ F : Finpartition (leafFinset t), if IsConvexPartition t F then X ^ F.parts.card else 0

open Classical in
/-- The generating polynomial of the convex partitions of the leaves with a marked open block,
by number of blocks other than the marked one. -/
private noncomputable def openPoly (t : PlaneTree α) : ℕ[X] :=
  ∑ F : Finpartition (leafFinset t), ∑ B ∈ F.parts,
    if IsOpenBlock t F B then X ^ (F.parts.card - 1) else 0

private theorem coeff_convPoly (t : PlaneTree α) (k : ℕ) :
    (convPoly t).coeff k = convexColoringCount t k := by
  classical
  rw [convPoly, convexColoringCount, finsetSum_coeff, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : IsConvexPartition t F
  · simp only [hF, ↓reduceIte, coeff_X_pow, and_true, eq_comm]
  · simp only [hF, ↓reduceIte, coeff_zero, and_false]

/-! #### The leaf -/

private theorem parts_leaf (a : α) (F : Finpartition (leafFinset (.leaf a))) :
    F.parts = {{a}} := by
  have hsub : ∀ B ∈ F.parts, B = {a} := fun B hB =>
    (Finset.subset_singleton_iff.1 (F.subset hB)).resolve_left (F.ne_empty hB)
  obtain ⟨B, hB⟩ := F.parts_nonempty (Finset.singleton_ne_empty a)
  ext B'
  rw [Finset.mem_singleton]
  exact ⟨hsub B', fun h => h ▸ hsub B hB ▸ hB⟩

private theorem isExt_leaf (a : α) (F : Finpartition (leafFinset (.leaf a))) :
    IsExt (.leaf a) F (fun _ => {()}) :=
  ⟨fun _ _ _ _ _ => Finset.mem_singleton_self _, fun _ _ => isConnectedSet_singleton _,
    fun B hB B' hB' hne => by
      rw [parts_leaf, Finset.mem_singleton] at hB hB'
      exact absurd (hB.trans hB'.symm) hne⟩

private theorem convPoly_leaf (a : α) : convPoly (.leaf a) = X := by
  classical
  have hF : ∀ F : Finpartition (leafFinset (.leaf a)),
      (if IsConvexPartition (.leaf a) F then X ^ F.parts.card else 0 : ℕ[X]) = X := by
    intro F
    rw [ite_eq_left (isConvexPartition_iff.2 ⟨_, isExt_leaf a F⟩), parts_leaf,
      Finset.card_singleton, pow_one]
  have : Subsingleton (Finpartition (leafFinset (.leaf a))) :=
    ⟨fun F G => Finpartition.ext ((parts_leaf a F).trans (parts_leaf a G).symm)⟩
  rw [convPoly, Fintype.sum_subsingleton _
    (Finpartition.indiscrete (a := leafFinset (.leaf a)) (Finset.singleton_ne_empty a)), hF]

private theorem openPoly_leaf (a : α) : openPoly (.leaf a) = 1 := by
  classical
  have hF : ∀ F : Finpartition (leafFinset (.leaf a)),
      (∑ B ∈ F.parts, if IsOpenBlock (.leaf a) F B then X ^ (F.parts.card - 1) else 0 : ℕ[X])
        = 1 := by
    intro F
    rw [parts_leaf, Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, pow_zero,
      ite_eq_left]
    refine ⟨by rw [parts_leaf]; exact Finset.mem_singleton_self _, _, isExt_leaf a F,
      Finset.mem_singleton_self _⟩
  have : Subsingleton (Finpartition (leafFinset (.leaf a))) :=
    ⟨fun F G => Finpartition.ext ((parts_leaf a F).trans (parts_leaf a G).symm)⟩
  rw [openPoly, Fintype.sum_subsingleton _
    (Finpartition.indiscrete (a := leafFinset (.leaf a)) (Finset.singleton_ne_empty a)), hF]

end Count

/-! #### The recursion at a node -/

section Recursion

open Polynomial

variable [DecidableEq α] {l r : PlaneTree α} (hd : Disjoint (leafFinset l) (leafFinset r))
include hd

private theorem not_straddles_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) :
    ∀ B ∈ (combine hd FL FR).parts, ¬Straddles l r B := by
  intro B hB hst
  rcases Finset.mem_union.1 hB with hB | hB
  · have h := hst.2
    rw [inter_right_eq_empty hd (FL.subset hB)] at h
    exact Finset.not_nonempty_empty h
  · have h := hst.1
    rw [inter_left_eq_empty hd (FR.subset hB)] at h
    exact Finset.not_nonempty_empty h

private theorem straddles_union {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {B C : Finset α} (hB : B ∈ FL.parts)
    (hC : C ∈ FR.parts) : Straddles l r (B ∪ C) := by
  refine ⟨?_, ?_⟩
  · rw [union_inter_left hd (FL.subset hB) (FR.subset hC)]
    exact FL.nonempty_of_mem_parts hB
  · rw [union_inter_right hd (FL.subset hB) (FR.subset hC)]
    exact FR.nonempty_of_mem_parts hC

/-- In a merge, the merged block is the only straddling block. -/
private theorem straddles_merge_iff {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {B C : Finset α} (hB : B ∈ FL.parts)
    (hC : C ∈ FR.parts) {X : Finset α} (hX : X ∈ (merge hd FL hB FR hC).parts)
    (hst : Straddles l r X) : X = B ∪ C := by
  rw [merge_parts] at hX
  rcases Finset.mem_insert.1 hX with h | hX
  · exact h
  rcases Finset.mem_union.1 hX with hX | hX
  · have h := hst.2
    rw [inter_right_eq_empty hd (FL.subset (Finset.mem_of_mem_erase hX))] at h
    exact absurd h Finset.not_nonempty_empty
  · have h := hst.1
    rw [inter_left_eq_empty hd (FR.subset (Finset.mem_of_mem_erase hX))] at h
    exact absurd h Finset.not_nonempty_empty

private theorem card_res_of_not_straddles {F : Finpartition (leafFinset (.node l r))}
    (hF : ∀ B ∈ F.parts, ¬Straddles l r B) :
    F.parts.card = (resL F).parts.card + (resR F).parts.card := by
  conv_lhs => rw [← combine_res hd hF]
  exact card_combine hd _ _

private theorem card_res_of_straddles {F : Finpartition (leafFinset (.node l r))} {D : Finset α}
    (hD : D ∈ F.parts) (hst : Straddles l r D)
    (hu : ∀ B ∈ F.parts, Straddles l r B → B = D) :
    F.parts.card + 1 = (resL F).parts.card + (resR F).parts.card := by
  conv_lhs => rw [← merge_res hd hD hst hu]
  exact card_merge hd _ _ _ _

omit hd in
private theorem card_parts_pos {s : Finset α} (hs : s.Nonempty) (F : Finpartition s) :
    0 < F.parts.card :=
  Finset.card_pos.2 (F.parts_nonempty (Finset.nonempty_iff_ne_empty.1 hs))

omit hd in
private theorem leafFinset_nonempty : ∀ t : PlaneTree α, (leafFinset t).Nonempty
  | .leaf a => Finset.singleton_nonempty a
  | .node l _ => (leafFinset_nonempty l).mono Finset.subset_union_left

/-- A chosen straddling block. -/
private noncomputable def strBlock (F : Finpartition (leafFinset (.node l r)))
    (h : ∃ B ∈ F.parts, Straddles l r B) : Finset α :=
  Classical.choose h

omit hd in
private theorem strBlock_spec (F : Finpartition (leafFinset (.node l r)))
    (h : ∃ B ∈ F.parts, Straddles l r B) :
    strBlock F h ∈ F.parts ∧ Straddles l r (strBlock F h) :=
  Classical.choose_spec h

private theorem strBlock_merge {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {B C : Finset α} (hB : B ∈ FL.parts) (hC : C ∈ FR.parts)
    (h : ∃ X ∈ (merge hd FL hB FR hC).parts, Straddles l r X) :
    strBlock (merge hd FL hB FR hC) h = B ∪ C :=
  straddles_merge_iff hd hB hC (strBlock_spec _ h).1 (strBlock_spec _ h).2

omit hd in
open Classical in
private theorem convPoly_node (hd : Disjoint (leafFinset l) (leafFinset r)) :
    convPoly (.node l r) = convPoly l * convPoly r + X * openPoly l * openPoly r := by
  have hLne := leafFinset_nonempty l
  have hRne := leafFinset_nonempty r
  set CL := (Finset.univ : Finset (Finpartition (leafFinset l))).filter (IsConvexPartition l)
  set CR := (Finset.univ : Finset (Finpartition (leafFinset r))).filter (IsConvexPartition r)
  set OL := ((Finset.univ : Finset (Finpartition (leafFinset l))).sigma fun FL => FL.parts).filter
    (fun q => IsOpenBlock l q.1 q.2) with hOL
  set OR := ((Finset.univ : Finset (Finpartition (leafFinset r))).sigma fun FR => FR.parts).filter
    (fun q => IsOpenBlock r q.1 q.2) with hOR
  have e0 : convPoly (.node l r) = ∑ F ∈ (Finset.univ : Finset (Finpartition
      (leafFinset (.node l r)))).filter (IsConvexPartition (.node l r)), X ^ F.parts.card := by
    rw [convPoly, Finset.sum_filter]
  have e1 : convPoly l = ∑ F ∈ CL, X ^ F.parts.card := by rw [convPoly, Finset.sum_filter]
  have e2 : convPoly r = ∑ F ∈ CR, X ^ F.parts.card := by rw [convPoly, Finset.sum_filter]
  have e3 : openPoly l = ∑ q ∈ OL, X ^ (q.1.parts.card - 1) := by
    rw [openPoly, Finset.sum_filter, Finset.sum_sigma]
  have e4 : openPoly r = ∑ q ∈ OR, X ^ (q.1.parts.card - 1) := by
    rw [openPoly, Finset.sum_filter, Finset.sum_sigma]
  rw [e0, e1, e2, e3, e4, ← Finset.sum_filter_add_sum_filter_not _
    (fun F => ∃ B ∈ F.parts, Straddles l r B), add_comm]
  congr 1
  · -- no straddling block: the combinations
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun F _ => (resL F, resR F)) (fun p _ => combine hd p.1 p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hF
      obtain ⟨S, hS⟩ := isConvexPartition_iff.1 hF.1
      simp only [CL, CR, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨isConvexPartition_iff.2 ⟨_, isExt_resL hS⟩,
        isConvexPartition_iff.2 ⟨_, isExt_resR hd hS⟩⟩
    · intro p hp
      simp only [CL, CR, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨SL, hSL⟩ := isConvexPartition_iff.1 hp.1
      obtain ⟨SR, hSR⟩ := isConvexPartition_iff.1 hp.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      exact ⟨isConvexPartition_iff.2 ⟨_, isExt_combine hd hSL hSR⟩,
        not_straddles_combine hd _ _⟩
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hF
      exact combine_res hd hF.2
    · intro p _
      exact Prod.ext (resL_combine hd _ _) (resR_combine hd _ _)
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hF
      rw [card_res_of_not_straddles hd hF.2, pow_add]
  · -- one straddling block: the merges
    rw [Finset.mul_sum OL, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij'
      (fun F hF => (⟨resL F, strBlock F (Finset.mem_filter.1 hF).2 ∩ leafFinset l⟩,
        ⟨resR F, strBlock F (Finset.mem_filter.1 hF).2 ∩ leafFinset r⟩))
      (fun q hq => merge hd q.1.1 (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2.1
        q.2.1 (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2.1) ?_ ?_ ?_ ?_ ?_
    · intro F hF
      obtain ⟨hDF, hst⟩ := strBlock_spec F (Finset.mem_filter.1 hF).2
      obtain ⟨S, hS⟩ := isConvexPartition_iff.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).2
      simp only [hOL, hOR, Finset.mem_product, Finset.mem_filter, Finset.mem_sigma,
        Finset.mem_univ, true_and]
      exact ⟨⟨mem_resL_of_straddles hDF hst, isOpenBlock_resL_of_straddles hd hS hDF hst⟩,
        ⟨mem_resR_of_straddles hDF hst, isOpenBlock_resR_of_straddles hd hS hDF hst⟩⟩
    · intro q hq
      have hqL := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2
      have hqR := (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨isConvexPartition_merge hd hqL hqR, q.1.2 ∪ q.2.2, Finset.mem_insert_self _ _,
        straddles_union hd hqL.1 hqR.1⟩
    · intro F hF
      obtain ⟨hDF, hst⟩ := strBlock_spec F (Finset.mem_filter.1 hF).2
      obtain ⟨S, hS⟩ := isConvexPartition_iff.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).2
      exact merge_res hd hDF hst fun B hB hstB => straddles_unique hd hS hB hDF hstB hst
    · rintro ⟨⟨FL, B⟩, ⟨FR, C⟩⟩ hq
      have hqL : IsOpenBlock l FL B := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2
      have hqR : IsOpenBlock r FR C := (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2
      dsimp only
      rw [strBlock_merge hd hqL.1 hqR.1]
      refine Prod.ext (Sigma.ext (resL_merge hd _ _ _ _) (heq_of_eq ?_))
        (Sigma.ext (resR_merge hd _ _ _ _) (heq_of_eq ?_))
      · exact union_inter_left hd (FL.subset hqL.1) (FR.subset hqR.1)
      · exact union_inter_right hd (FL.subset hqL.1) (FR.subset hqR.1)
    · intro F hF
      obtain ⟨hDF, hst⟩ := strBlock_spec F (Finset.mem_filter.1 hF).2
      obtain ⟨S, hS⟩ := isConvexPartition_iff.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).2
      have hc := card_res_of_straddles hd hDF hst fun B hB hstB =>
        straddles_unique hd hS hB hDF hstB hst
      have h₁ := card_parts_pos hLne (resL F)
      have h₂ := card_parts_pos hRne (resR F)
      dsimp only
      rw [← pow_succ', ← pow_add]
      congr 1
      omega

omit hd in
open Classical in
private theorem openPoly_node (hd : Disjoint (leafFinset l) (leafFinset r)) :
    openPoly (.node l r) =
      openPoly l * openPoly r + openPoly l * convPoly r + convPoly l * openPoly r := by
  have hLne := leafFinset_nonempty l
  have hRne := leafFinset_nonempty r
  set CL := (Finset.univ : Finset (Finpartition (leafFinset l))).filter (IsConvexPartition l)
    with hCL
  set CR := (Finset.univ : Finset (Finpartition (leafFinset r))).filter (IsConvexPartition r)
    with hCR
  set OL := ((Finset.univ : Finset (Finpartition (leafFinset l))).sigma fun FL => FL.parts).filter
    (fun q => IsOpenBlock l q.1 q.2) with hOL
  set OR := ((Finset.univ : Finset (Finpartition (leafFinset r))).sigma fun FR => FR.parts).filter
    (fun q => IsOpenBlock r q.1 q.2) with hOR
  set ON := ((Finset.univ : Finset (Finpartition (leafFinset (.node l r)))).sigma
    fun F => F.parts).filter (fun q => IsOpenBlock (.node l r) q.1 q.2) with hON
  have e0 : openPoly (.node l r) = ∑ q ∈ ON, X ^ (q.1.parts.card - 1) := by
    rw [openPoly, Finset.sum_filter, Finset.sum_sigma]
  have e1 : convPoly l = ∑ F ∈ CL, X ^ F.parts.card := by rw [convPoly, Finset.sum_filter]
  have e2 : convPoly r = ∑ F ∈ CR, X ^ F.parts.card := by rw [convPoly, Finset.sum_filter]
  have e3 : openPoly l = ∑ q ∈ OL, X ^ (q.1.parts.card - 1) := by
    rw [openPoly, Finset.sum_filter, Finset.sum_sigma]
  have e4 : openPoly r = ∑ q ∈ OR, X ^ (q.1.parts.card - 1) := by
    rw [openPoly, Finset.sum_filter, Finset.sum_sigma]
  have memON : ∀ q, q ∈ ON ↔ IsOpenBlock (.node l r) q.1 q.2 := fun q => by
    simp only [hON, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    exact fun h => h.1
  have memOL : ∀ q, q ∈ OL ↔ IsOpenBlock l q.1 q.2 := fun q => by
    simp only [hOL, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    exact fun h => h.1
  have memOR : ∀ q, q ∈ OR ↔ IsOpenBlock r q.1 q.2 := fun q => by
    simp only [hOR, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    exact fun h => h.1
  have memCL : ∀ F, F ∈ CL ↔ IsConvexPartition l F := fun F => by
    simp only [hCL, Finset.mem_filter, Finset.mem_univ, true_and]
  have memCR : ∀ F, F ∈ CR ↔ IsConvexPartition r F := fun F => by
    simp only [hCR, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e0, e1, e2, e3, e4, ← Finset.sum_filter_add_sum_filter_not ON
    (fun q => Straddles l r q.2), ← Finset.sum_filter_add_sum_filter_not
    (ON.filter fun q => ¬Straddles l r q.2) (fun q => q.2 ⊆ leafFinset l), add_assoc]
  congr 1
  · -- the marked block straddles: the merges
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij'
      (fun q _ => (⟨resL q.1, q.2 ∩ leafFinset l⟩, ⟨resR q.1, q.2 ∩ leafFinset r⟩))
      (fun p hp => ⟨merge hd p.1.1 ((memOL _).1 (Finset.mem_product.1 hp).1).1
        p.2.1 ((memOR _).1 (Finset.mem_product.1 hp).2).1, p.1.2 ∪ p.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨F, D⟩ hq
      obtain ⟨hq, hst⟩ := Finset.mem_filter.1 hq
      have hO : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hst : Straddles l r D := hst
      obtain ⟨hDF, S, hS, -⟩ := hO
      exact Finset.mem_product.2 ⟨(memOL _).2 (isOpenBlock_resL_of_straddles hd hS hDF hst),
        (memOR _).2 (isOpenBlock_resR_of_straddles hd hS hDF hst)⟩
    · rintro ⟨⟨FL, B⟩, ⟨FR, C⟩⟩ hp
      have hqL : IsOpenBlock l FL B := (memOL _).1 (Finset.mem_product.1 hp).1
      have hqR : IsOpenBlock r FR C := (memOR _).1 (Finset.mem_product.1 hp).2
      dsimp only
      refine Finset.mem_filter.2 ⟨(memON _).2 ?_, straddles_union hd hqL.1 hqR.1⟩
      exact isOpenBlock_of_straddles hd (isConvexPartition_merge hd hqL hqR)
        (Finset.mem_insert_self _ _) (straddles_union hd hqL.1 hqR.1)
    · rintro ⟨F, D⟩ hq
      obtain ⟨hq, hst⟩ := Finset.mem_filter.1 hq
      have hO : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hst : Straddles l r D := hst
      obtain ⟨hDF, S, hS, -⟩ := hO
      have hDD : D ∩ leafFinset l ∪ D ∩ leafFinset r = D := by
        rw [← Finset.inter_union_distrib_left]
        exact inter_eq_self_of_subset (F.subset hDF)
      exact Sigma.ext (merge_res hd hDF hst fun B hB hstB => straddles_unique hd hS hB hDF hstB hst)
        (heq_of_eq hDD)
    · rintro ⟨⟨FL, B⟩, ⟨FR, C⟩⟩ hp
      have hqL : IsOpenBlock l FL B := (memOL _).1 (Finset.mem_product.1 hp).1
      have hqR : IsOpenBlock r FR C := (memOR _).1 (Finset.mem_product.1 hp).2
      dsimp only
      exact Prod.ext (Sigma.ext (resL_merge hd FL hqL.1 FR hqR.1)
          (heq_of_eq (union_inter_left hd (FL.subset hqL.1) (FR.subset hqR.1))))
        (Sigma.ext (resR_merge hd FL hqL.1 FR hqR.1)
          (heq_of_eq (union_inter_right hd (FL.subset hqL.1) (FR.subset hqR.1))))
    · rintro ⟨F, D⟩ hq
      obtain ⟨hq, hst⟩ := Finset.mem_filter.1 hq
      have hO : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hst : Straddles l r D := hst
      obtain ⟨hDF, S, hS, -⟩ := hO
      have hc := card_res_of_straddles hd hDF hst fun B hB hstB =>
        straddles_unique hd hS hB hDF hstB hst
      have h₁ := card_parts_pos hLne (resL F)
      have h₂ := card_parts_pos hRne (resR F)
      dsimp only
      rw [← pow_add]
      congr 1
      omega
  congr 1
  · -- the marked block lies on the left: combinations with a marked left block
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun q _ => (⟨resL q.1, q.2⟩, resR q.1))
      (fun p _ => ⟨combine hd p.1.1 p.2, p.1.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨F, D⟩ hq
      obtain ⟨⟨hq, -⟩, hDL⟩ := Finset.mem_filter.1 hq |>.imp_left Finset.mem_filter.1
      have hq : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hDL : D ⊆ leafFinset l := hDL
      obtain ⟨-, hopen⟩ := of_isOpenBlock_left hd hq hDL
      obtain ⟨-, S, hS, -⟩ := hq
      exact Finset.mem_product.2 ⟨(memOL _).2 hopen,
        (memCR _).2 (isConvexPartition_iff.2 ⟨_, isExt_resR hd hS⟩)⟩
    · rintro ⟨⟨FL, D⟩, FR⟩ hp
      have hqL : IsOpenBlock l FL D := (memOL _).1 (Finset.mem_product.1 hp).1
      have hqR : IsConvexPartition r FR := (memCR _).1 (Finset.mem_product.1 hp).2
      dsimp only
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(memON _).2
        (isOpenBlock_combine_left hd hqL hqR), not_straddles_combine hd FL FR D
          (Finset.mem_union_left FR.parts hqL.1)⟩, FL.subset hqL.1⟩
    · rintro ⟨F, D⟩ hq
      obtain ⟨⟨hq, -⟩, hDL⟩ := Finset.mem_filter.1 hq |>.imp_left Finset.mem_filter.1
      have hq : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hDL : D ⊆ leafFinset l := hDL
      obtain ⟨hns, -⟩ := of_isOpenBlock_left hd hq hDL
      exact Sigma.ext (combine_res hd hns) HEq.rfl
    · rintro ⟨⟨FL, D⟩, FR⟩ _
      exact Prod.ext (Sigma.ext (resL_combine hd _ _) HEq.rfl) (resR_combine hd _ _)
    · rintro ⟨F, D⟩ hq
      obtain ⟨⟨hq, -⟩, hDL⟩ := Finset.mem_filter.1 hq |>.imp_left Finset.mem_filter.1
      have hq : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hDL : D ⊆ leafFinset l := hDL
      obtain ⟨hns, -⟩ := of_isOpenBlock_left hd hq hDL
      have hc := card_res_of_not_straddles hd hns
      have h₁ := card_parts_pos hLne (resL F)
      dsimp only
      rw [← pow_add]
      congr 1
      omega
  · -- the marked block lies on the right: combinations with a marked right block
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun q _ => (resL q.1, ⟨resR q.1, q.2⟩))
      (fun p _ => ⟨combine hd p.1 p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨F, D⟩ hq
      obtain ⟨⟨hq, hns⟩, hDL⟩ := Finset.mem_filter.1 hq |>.imp_left Finset.mem_filter.1
      have hq : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hns : ¬Straddles l r D := hns
      have hDL : ¬D ⊆ leafFinset l := hDL
      have hDR : D ⊆ leafFinset r :=
        (subset_or_subset (F.subset hq.1) hns).resolve_left (fun h => hDL h.2) |>.2
      obtain ⟨-, hopen⟩ := of_isOpenBlock_right hd hq hDR
      obtain ⟨-, S, hS, -⟩ := hq
      exact Finset.mem_product.2 ⟨(memCL _).2 (isConvexPartition_iff.2 ⟨_, isExt_resL hS⟩),
        (memOR _).2 hopen⟩
    · rintro ⟨FL, ⟨FR, D⟩⟩ hp
      have hqL : IsConvexPartition l FL := (memCL _).1 (Finset.mem_product.1 hp).1
      have hqR : IsOpenBlock r FR D := (memOR _).1 (Finset.mem_product.1 hp).2
      dsimp only
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(memON _).2
        (isOpenBlock_combine_right hd hqL hqR), not_straddles_combine hd FL FR D
          (Finset.mem_union_right FL.parts hqR.1)⟩, fun h => ?_⟩
      obtain ⟨c, hc⟩ := FR.nonempty_of_mem_parts hqR.1
      exact Finset.disjoint_left.1 hd (h hc) (FR.subset hqR.1 hc)
    · rintro ⟨F, D⟩ hq
      obtain ⟨⟨hq, hns⟩, hDL⟩ := Finset.mem_filter.1 hq |>.imp_left Finset.mem_filter.1
      have hq : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hns : ¬Straddles l r D := hns
      have hDL : ¬D ⊆ leafFinset l := hDL
      have hDR : D ⊆ leafFinset r :=
        (subset_or_subset (F.subset hq.1) hns).resolve_left (fun h => hDL h.2) |>.2
      obtain ⟨hns', -⟩ := of_isOpenBlock_right hd hq hDR
      exact Sigma.ext (combine_res hd hns') HEq.rfl
    · rintro ⟨FL, ⟨FR, D⟩⟩ _
      exact Prod.ext (resL_combine hd _ _) (Sigma.ext (resR_combine hd _ _) HEq.rfl)
    · rintro ⟨F, D⟩ hq
      obtain ⟨⟨hq, hns⟩, hDL⟩ := Finset.mem_filter.1 hq |>.imp_left Finset.mem_filter.1
      have hq : IsOpenBlock (.node l r) F D := (memON _).1 hq
      have hns : ¬Straddles l r D := hns
      have hDL : ¬D ⊆ leafFinset l := hDL
      have hDR : D ⊆ leafFinset r :=
        (subset_or_subset (F.subset hq.1) hns).resolve_left (fun h => hDL h.2) |>.2
      obtain ⟨hns', -⟩ := of_isOpenBlock_right hd hq hDR
      have hc := card_res_of_not_straddles hd hns'
      have h₂ := card_parts_pos hRne (resR F)
      dsimp only
      rw [← pow_add]
      congr 1
      omega

end Recursion

/-! ### The count -/

section Main

open Polynomial

variable [DecidableEq α]

omit [DecidableEq α] in
private theorem mem_leafFinset_iff [DecidableEq α] {a : α} :
    ∀ {t : PlaneTree α}, a ∈ leafFinset t ↔ a ∈ t.leaves
  | .leaf b => by simp [leafFinset, PlaneTree.leaves]
  | .node l r => by
    rw [leafFinset, Finset.mem_union, mem_leafFinset_iff, mem_leafFinset_iff]
    simp [PlaneTree.leaves]

private theorem polys_eq : ∀ t : PlaneTree α, t.leaves.Nodup →
    convPoly t = (AB (leafFinset t).card).1 ∧ openPoly t = (AB (leafFinset t).card).2
  | .leaf a, _ => by
    rw [convPoly_leaf, openPoly_leaf]
    simp [leafFinset, AB]
  | .node l r, h => by
    have h' : (l.leaves + r.leaves).Nodup := h
    rw [Multiset.nodup_add] at h'
    obtain ⟨hl, hr, hdisj⟩ := h'
    have hd : Disjoint (leafFinset l) (leafFinset r) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact Multiset.disjoint_left.1 hdisj (mem_leafFinset_iff.1 ha) (mem_leafFinset_iff.1 hb)
    obtain ⟨ihl1, ihl2⟩ := polys_eq l hl
    obtain ⟨ihr1, ihr2⟩ := polys_eq r hr
    have hcard : (leafFinset (.node l r)).card = (leafFinset l).card + (leafFinset r).card :=
      Finset.card_union_of_disjoint hd
    rw [convPoly_node hd, openPoly_node hd, hcard, (AB_add _ _).1, (AB_add _ _).2, ihl1, ihl2,
      ihr1, ihr2]
    exact ⟨rfl, rfl⟩

end Main

section Final

variable [DecidableEq α]

/-- **Number of convex colorings** (Alexeev and Alekseyev 2016, Theorem 1, quoting Steel
1992, Proposition 1): a rooted binary tree with `n ≥ 1` distinctly labeled leaves has exactly
`C(2n-k-1, k-1)` convex `k`-colorings for every `1 ≤ k ≤ n`, and exactly the Fibonacci number
`F_{2n-1}` (`F_1 = F_2 = 1`) of convex colorings in total.

Source: Alexeev and Alekseyev (2016), Theorem 1. -/
theorem convexColoringCount_eq_choose_and_total_eq_fib (t : PlaneTree α) (n : ℕ)
    (hNodup : t.leaves.Nodup) (hn : (leafFinset t).card = n) (hn1 : 1 ≤ n) :
    (∀ k, 1 ≤ k → k ≤ n → convexColoringCount t k = (2 * n - k - 1).choose (k - 1)) ∧
    convexColoringTotal t = Nat.fib (2 * n - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hP := (polys_eq t hNodup).1
  rw [hn] at hP
  obtain ⟨hA, hA0, -⟩ := coeff_AB N
  have hcount : ∀ k, convexColoringCount t k = ((AB (N + 1)).1).coeff k := fun k => by
    rw [← coeff_convPoly, hP]
  refine ⟨fun k hk1 hkn => ?_, ?_⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hcount, hA]
    congr 1; omega
  · rw [convexColoringTotal, hn, Finset.sum_range_succ', hcount 0, hA0, add_zero,
      show 2 * (N + 1) - 1 = 2 * N + 1 by omega, ← sum_choose_eq_fib N]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcount, hA]

end Final

end WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
