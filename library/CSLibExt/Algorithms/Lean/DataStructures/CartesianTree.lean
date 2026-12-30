/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.MinMax

/-!
# Cartesian trees

The Cartesian tree of a list is the binary tree whose inorder traversal is the
list itself and which is heap-ordered by value: the root is the minimum element,
the left subtree is built from the elements before that minimum, and the right
subtree from the elements after it. This is the treap view of an array: with
priorities in place of values it is the structure behind randomized search trees
and range-minimum queries (La Rocca, *Advanced Algorithms and Data Structures*,
ch. 3; Demaine, MIT 6.851, Lecture 15).

`build` recursively splits its input at the (first) minimum. Recursion is on an
explicit fuel initialized to the input length; each split produces strictly
shorter lists, so the fuel bound `xs.length ≤ n` maintained in the correctness
proofs is exactly termination by list length. When the minimum occurs several
times, splitting at its first occurrence still yields a heap-ordered tree with
the correct inorder traversal.

The machine-checked results are `inorder_build` (the inorder traversal of
`build xs` is `xs`), `heapOrdered_build` (the result satisfies the recursive
`HeapOrdered` predicate), `root_build_min` (the root is a minimum of the input),
and `perm_build` (the elements are a permutation of the input). The split
helper is specified by `splitAtFirst_spec` (reconstruction from the two
parts) together with `splitAtFirst_not_mem_fst` (the split value does not
occur in the left part, i.e. the split is at its first occurrence). No cost model is
formalized; this splitting construction takes quadratic time in the worst case,
while the classic stack-based construction is linear.
-/

set_option autoImplicit false

universe u

@[expose] public section

namespace Cslib.Algorithms.Lean
namespace CartesianTree

variable {α : Type u}

/-- **Min-heap ordered binary tree.** Let $\alpha$ be a type with a relation $\le$. A binary tree
with keys in $\alpha$ is min-heap ordered when, at every node, the key $k$ of that node satisfies
$k \le y$ for every key $y$ in its left subtree and every key $y$ in its right subtree. The empty
tree is min-heap ordered. -/
public def HeapOrdered [LE α] : BinaryTree α → Prop
  | .nil => True
  | .node key left right =>
      HeapOrdered left ∧ HeapOrdered right ∧
        BinarySearchTree.All (key ≤ ·) left ∧
        BinarySearchTree.All (key ≤ ·) right

/-- **Optional root key of a binary tree.** For a binary tree $T$ with keys in $\alpha$, the
root key of $T$ is an optional element of $\alpha$: it is absent (none) when $T$ is empty, and it
is $k$ when the top node of $T$ holds the key $k$. -/
public def root : BinaryTree α → Option α
  | .nil => none
  | .node key _ _ => some key

@[simp] public theorem root_empty : root (.nil : BinaryTree α) = none :=
  rfl

@[simp] public theorem root_node {left right : BinaryTree α} {key : α} :
    root (.node key left right) = some key :=
  rfl

/-- **A predicate holds on every key iff it holds along the inorder traversal.** For every
predicate $p$ on $\alpha$ and every binary tree $T$ with keys in $\alpha$, every key of $T$
satisfies $p$ if and only if every element of the inorder traversal of $T$ satisfies $p$. -/
public theorem all_iff_forall_inorder {p : α → Prop} {tree : BinaryTree α} :
    BinarySearchTree.All p tree ↔
      ∀ x ∈ BinarySearchTree.inorder tree, p x := by
  rw [BinarySearchTree.all_iff_forall_mem]
  constructor
  · intro h x hx
    exact h x (BinarySearchTree.mem_inorder.mp hx)
  · intro h x hx
    exact h x (BinarySearchTree.mem_inorder.mpr hx)

/-- **The root of a binary tree is one of its keys.** For every binary tree $T$ and every key $k$,
if $T$ is nonempty with root key $k$, then $k$ is a key of $T$. -/
public theorem mem_of_root_eq_some {tree : BinaryTree α} {key : α}
    (hRoot : root tree = some key) : key ∈ tree := by
  cases tree with
  | nil => simp at hRoot
  | node key' left right =>
    simp only [root_node, Option.some.injEq] at hRoot
    subst hRoot
    exact Or.inr (Or.inl rfl)

/-- **The root of a heap-ordered tree is below every key.** Let $T$ be a binary tree over a
preordered type that is heap-ordered (in min-heap order). If $T$ has root key $k$, then
$k \le x$ for every key $x$ occurring in $T$. -/
public theorem root_le_of_heapOrdered [Preorder α] {tree : BinaryTree α}
    {key : α}
    (hHeap : HeapOrdered tree) (hRoot : root tree = some key) :
    ∀ x ∈ tree, key ≤ x := by
  cases tree with
  | nil => simp at hRoot
  | node key' left right =>
    simp only [root_node, Option.some.injEq] at hRoot
    obtain rfl : key' = key := hRoot
    obtain ⟨-, -, hAllLeft, hAllRight⟩ := hHeap
    intro x hx
    rcases hx with hx | rfl | hx
    · exact (BinarySearchTree.all_iff_forall_mem.mp hAllLeft) x hx
    · exact le_refl _
    · exact (BinarySearchTree.all_iff_forall_mem.mp hAllRight) x hx

section SplitAtFirst

variable [DecidableEq α]

/-- **Splitting a list at the first occurrence of a value.** For a value $m$ of a type with
decidable equality and a list $xs$, the split of $xs$ at $m$ is the pair of the part of $xs$
before the first occurrence of $m$ and the part after it; that occurrence itself is dropped. If
$m$ does not occur in $xs$, the split is the pair of $xs$ and the empty list.

Only equality on the element type is needed, not the linear order required to build Cartesian
trees. -/
public def splitAtFirst (m : α) : List α → List α × List α
  | [] => ([], [])
  | a :: as =>
      if a = m then ([], as)
      else
        let rest := splitAtFirst m as
        (a :: rest.1, rest.2)

/-- If $m$ occurs in a list $xs$ over a type with decidable equality, splitting at its first
occurrence gives parts that reconstruct $xs$ with $m$ between them and omit $m$ on the left. -/
private theorem splitAtFirst_eq_and_not_mem (m : α) (xs : List α) (hm : m ∈ xs) :
    (splitAtFirst m xs).1 ++ m :: (splitAtFirst m xs).2 = xs ∧ m ∉ (splitAtFirst m xs).1 := by
  induction xs with
  | nil => simp at hm
  | cons a as ih =>
    by_cases h : a = m
    · simp [splitAtFirst, h]
    · obtain ⟨hEq, hNotMem⟩ := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm h))
      simp [splitAtFirst, h, Ne.symm h, hEq, hNotMem]

public theorem splitAtFirst_spec (m : α) :
    ∀ (xs : List α), m ∈ xs →
      (splitAtFirst m xs).1 ++ m :: (splitAtFirst m xs).2 = xs ∧
        (splitAtFirst m xs).1.length < xs.length ∧
        (splitAtFirst m xs).2.length < xs.length := by
  intro xs hm
  have hEq := (splitAtFirst_eq_and_not_mem m xs hm).1
  have hLen := congrArg List.length hEq
  rw [List.length_append, List.length_cons] at hLen
  exact ⟨hEq, by omega, by omega⟩

/-- **Splitting at the first occurrence leaves the value out of the left part.** Let $m$ be an
element of a type with decidable equality and let $xs$ be a list in which $m$ occurs. When $xs$ is
split at the first occurrence of $m$, the left part does not contain $m$.

Together with the reconstruction property (the left part, then $m$, then the right part give back
$xs$), this characterizes the split point, including how duplicates of $m$ are handled when
building Cartesian trees; reconstruction alone would hold for a split at any occurrence. -/
public theorem splitAtFirst_not_mem_fst (m : α) :
    ∀ (xs : List α), m ∈ xs → m ∉ (splitAtFirst m xs).1 := by
  intro xs hm
  exact (splitAtFirst_eq_and_not_mem m xs hm).2

end SplitAtFirst

section Build

variable [LinearOrder α]

/-- **Minimum of a nonempty list.** For an element $a$ and a list $as$ over a linear order, the
left-fold minimum of $a$ and $as$ is the minimum of the list with head $a$ and tail $as$. It is
computed from the head: it equals $a$ when $as$ is empty, and when $as$ has head $b$ and tail $bs$
it equals the left-fold minimum of $\min(a, b)$ and $bs$. -/
public def listMin (a : α) : List α → α
  | [] => a
  | b :: bs => listMin (min a b) bs

private theorem listMin_eq_or_mem (a : α) (as : List α) :
    listMin a as = a ∨ listMin a as ∈ as := by
  induction as generalizing a with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    show listMin (min a b) bs = a ∨ listMin (min a b) bs ∈ b :: bs
    rcases ih (a := min a b) with h | h
    · rw [h]
      rcases min_choice a b with hMin | hMin
      · exact Or.inl hMin
      · exact Or.inr (by simp [hMin])
    · exact Or.inr (List.mem_cons_of_mem b h)

public theorem listMin_mem (a : α) (as : List α) : listMin a as ∈ a :: as := by
  rcases listMin_eq_or_mem a as with h | h
  · simp [h]
  · exact List.mem_cons_of_mem a h

public theorem listMin_le (a : α) (as : List α) :
    listMin a as ≤ a ∧ ∀ y ∈ as, listMin a as ≤ y := by
  induction as generalizing a with
  | nil => exact ⟨le_refl a, by simp⟩
  | cons b bs ih =>
    obtain ⟨hMin, hAll⟩ := ih (a := min a b)
    refine ⟨le_trans hMin (min_le_left a b), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans hMin (min_le_right _ _)
    · exact hAll y hy

public theorem listMin_le_of_mem {a : α} {as : List α} {y : α} (hy : y ∈ a :: as) :
    listMin a as ≤ y := by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (listMin_le _ _).1
  · exact (listMin_le _ _).2 _ hy

/-- **Fuel-bounded Cartesian tree construction.** Let $\alpha$ be a linear order. For a natural
number $n$ (the fuel) and a list $xs$ over $\alpha$, the tree built from $xs$ with fuel $n$ is
the empty tree if $n = 0$ or $xs$ is empty. Otherwise $n = k + 1$ and $xs$ is nonempty; let $m$
be the minimum of $xs$, and let $L$ and $R$ be the parts of $xs$ before and after the first
occurrence of $m$. Then the tree has root $m$, its left subtree is built from $L$ with fuel $k$,
and its right subtree is built from $R$ with fuel $k$.

Each split produces strictly shorter lists, so a fuel of at least the length of $xs$ never runs
out. -/
public def buildFuel : Nat → List α → BinaryTree α
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | n + 1, (a :: as) =>
      let m := listMin a as
      let parts := splitAtFirst m (a :: as)
      .node m (buildFuel n parts.1) (buildFuel n parts.2)

public theorem buildFuel_cons (n : Nat) (a : α) (as : List α) :
    buildFuel (n + 1) (a :: as) =
      .node (listMin a as)
        (buildFuel n (splitAtFirst (listMin a as) (a :: as)).1)
        (buildFuel n (splitAtFirst (listMin a as) (a :: as)).2) :=
  rfl

/-- **Cartesian tree of a list.** For a list $xs$ over a linear order, the Cartesian tree of $xs$
is the result of the fuel-bounded Cartesian tree construction on $xs$ with fuel equal to the
length of $xs$. So the empty list gives the empty tree, and otherwise the root is the minimum $m$
of $xs$, the left subtree is built in the same way from the elements before the first occurrence
of $m$, and the right subtree from the elements after that occurrence.

Its inorder traversal is $xs$ and it is min-heap ordered. -/
public def build (xs : List α) : BinaryTree α :=
  buildFuel xs.length xs

/-- For a list $xs$ over a linear order and a natural number $n$ at least the length of $xs$,
the tree built from $xs$ with fuel $n$ has inorder traversal $xs$ and is min-heap ordered. -/
private theorem buildFuel_spec (n : Nat) (xs : List α) (hLen : xs.length ≤ n) :
    BinarySearchTree.inorder (buildFuel n xs) = xs ∧ HeapOrdered (buildFuel n xs) := by
  induction n generalizing xs with
  | zero =>
    have hNil : xs = [] := by simpa using hLen
    exact ⟨hNil.symm, trivial⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨rfl, trivial⟩
    | cons a as =>
      obtain ⟨hEq, hLeft, hRight⟩ := splitAtFirst_spec _ _ (listMin_mem a as)
      obtain ⟨hInL, hHeapL⟩ := ih _ (Nat.le_of_lt_succ (hLeft.trans_le hLen))
      obtain ⟨hInR, hHeapR⟩ := ih _ (Nat.le_of_lt_succ (hRight.trans_le hLen))
      have hMin : ∀ y ∈ a :: as, listMin a as ≤ y := fun _ => listMin_le_of_mem
      rw [← hEq, List.forall_mem_append, List.forall_mem_cons] at hMin
      rw [buildFuel_cons, BinarySearchTree.inorder_node, hInL, hInR]
      refine ⟨hEq, hHeapL, hHeapR, ?_, ?_⟩
      · rw [all_iff_forall_inorder, hInL]
        exact hMin.1
      · rw [all_iff_forall_inorder, hInR]
        exact hMin.2.2

public theorem inorder_buildFuel :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n →
      BinarySearchTree.inorder (buildFuel n xs) = xs := by
  intro n xs hLen
  exact (buildFuel_spec n xs hLen).1

/-- **Inorder traversal of a Cartesian tree.** For every list $xs$ over a linear order, the
inorder traversal of the Cartesian tree of $xs$ is $xs$. -/
public theorem inorder_build (xs : List α) :
    BinarySearchTree.inorder (build xs) = xs :=
  inorder_buildFuel xs.length xs (le_refl xs.length)

/-- **The keys of a Cartesian tree permute its input.** For every list $xs$ over a linear order,
the inorder traversal of the Cartesian tree of $xs$ is a permutation of $xs$. -/
public theorem perm_build (xs : List α) :
    (BinarySearchTree.inorder (build xs)).Perm xs := by
  rw [inorder_build]

/-- **Keys of a Cartesian tree.** For every list $xs$ over a linear order and every element $x$,
$x$ is a key of the Cartesian tree of $xs$ if and only if $x$ occurs in $xs$. -/
public theorem mem_build {x : α} {xs : List α} : x ∈ build xs ↔ x ∈ xs := by
  rw [← BinarySearchTree.mem_inorder, inorder_build]

public theorem heapOrdered_buildFuel :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n → HeapOrdered (buildFuel n xs) := by
  intro n xs hLen
  exact (buildFuel_spec n xs hLen).2

/-- **Cartesian trees are heap-ordered.** For every list $xs$ over a linear order, the Cartesian
tree of $xs$ is min-heap ordered. -/
public theorem heapOrdered_build (xs : List α) : HeapOrdered (build xs) :=
  heapOrdered_buildFuel xs.length xs (le_refl xs.length)

/-- **The Cartesian tree of a nonempty list has a root.** For every nonempty list $xs$ over a
linearly ordered type, the Cartesian tree of $xs$ has a root key $m$. -/
public theorem root_build_cons_isSome (a : α) (as : List α) :
    ∃ m, root (build (a :: as)) = some m := by
  have hBuild : build (a :: as) = buildFuel (as.length + 1) (a :: as) := by
    simp [build]
  rw [hBuild, buildFuel_cons]
  exact ⟨listMin a as, rfl⟩

/-- **The root of a Cartesian tree is a minimum of the list.** Let $xs$ be a list over a
linearly ordered type. If the Cartesian tree of $xs$ has root key $m$, then $m$ occurs in $xs$
and $m \le y$ for every element $y$ of $xs$. -/
public theorem root_build_min {xs : List α} {m : α}
    (hRoot : root (build xs) = some m) :
    m ∈ xs ∧ ∀ y ∈ xs, m ≤ y := by
  have hMemTree : m ∈ build xs := mem_of_root_eq_some hRoot
  have hLeTree : ∀ x ∈ build xs, m ≤ x :=
    root_le_of_heapOrdered (heapOrdered_build xs) hRoot
  exact ⟨mem_build.mp hMemTree, fun y hy => hLeTree y (mem_build.mpr hy)⟩

end Build

end CartesianTree
end Cslib.Algorithms.Lean
