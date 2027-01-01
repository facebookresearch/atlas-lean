/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/HOL/Data_Structures/Array_Braun.thy` (Isabelle distribution):
Copyright (c) 1986-2026, University of Cambridge, Technische
Universitaet Muenchen, and contributors. All rights reserved.
Licensed under the BSD license of the Isabelle distribution.
Authors: Tobias Nipkow, with contributions by Thomas Sewell
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Splice
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Array
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Order.MinMax
import Mathlib.Tactic.NormNum

/-!
# Converting a list into a Braun tree (linear time)

`take_nths` (every-nth-sublists, (11.7)–(11.14)), `braun_list`
(Lemma 11.4 and its converse), `nodes` ((11.15)), `nth_nodes`
((11.16)), `brauns` ((11.17), the book's level-by-level recursion
through `nodes`) with Theorem 11.5 and Corollary 11.6 (`brauns1`),
and the running time of `brauns` (Lemma 11.7 via `Tbrauns_le`).

## Cost model

`Ttake` / `Tdrop` are `min n |xs| + 1`: one unit per element
traversed, plus one for the call. `Tnodes` follows the equations of
`nodes`; `Tnodes_eq` proves it is `|xs| + 1` (11.18).
`Tbrauns` is the book's recurrence with a trailing `+ 1` for the
dispatch itself. The counters measure calls of these functions,
not allocation, traversal, or total runtime.

## Deviations

All `min … (2 ^ k)` bounds are written with explicit parentheses:
`min xs.length 2 ^ k` would parse as `(min xs.length 2) ^ k`.

## Reference

Tobias Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026). The same
development is formalised in Isabelle in the Isabelle
distribution's `HOL-Data_Structures` theory (`Array_Braun.thy`).
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace BraunTree
open BinaryTree

variable {α : Type u}

/-- `take_nths i k xs`: the elements of `xs` at positions `i`, `i + 2^k`,
`i + 2 * 2^k`, … (book §11.5.3). -/
def take_nths : ℕ → ℕ → List α → List α
  | _, _, [] => []
  | 0, k, x :: xs => x :: take_nths (2 ^ k - 1) k xs
  | (i + 1), k, _ :: xs => take_nths i k xs

/-- `take_nths 0 k (x :: xs) = x :: take_nths (2 ^ k - 1) k xs`. -/
theorem take_nths_0_cons (x : α) (xs : List α) (k : ℕ) :
    take_nths 0 k (x :: xs) = x :: take_nths (2 ^ k - 1) k xs := rfl

/-- `take_nths (i + 1) k (x :: xs) = take_nths i k xs`. -/
theorem take_nths_succ_cons (i : ℕ) (x : α) (xs : List α) (k : ℕ) :
    take_nths (i + 1) k (x :: xs) = take_nths i k xs := rfl

/-- `take_nths 0 1 (x :: y :: xs) = x :: take_nths 0 1 xs`. -/
theorem take_nths_0_cons_cons (x y : α) (xs : List α) :
    take_nths 0 1 (x :: y :: xs) = x :: take_nths 0 1 xs := rfl

/-- `take_nths 1 1 (x :: y :: xs) = y :: take_nths 1 1 xs`. -/
theorem take_nths_1_cons_cons (x y : α) (xs : List α) :
    take_nths 1 1 (x :: y :: xs) = y :: take_nths 1 1 xs := rfl

/-- `take_nths 1 1 (x :: xs) = take_nths 0 1 xs`. -/
theorem take_nths_1_cons (x : α) (xs : List α) :
    take_nths 1 1 (x :: xs) = take_nths 0 1 xs := rfl

/-- `take_nths 2 1 (x :: xs) = take_nths 1 1 xs`. -/
theorem take_nths_2_cons (x : α) (xs : List α) :
    take_nths 2 1 (x :: xs) = take_nths 1 1 xs := rfl

/-- (11.7) `take_nths_drop`: `take_nths i k (xs.drop j) =
    take_nths (i + j) k xs`. -/
theorem take_nths_drop (i k : ℕ) : ∀ (j : ℕ) (xs : List α),
    take_nths i k (xs.drop j) = take_nths (i + j) k xs := by
  intro j xs
  induction j generalizing xs with
  | zero => simp
  | succ j ih => cases xs <;> simp [take_nths, ih]

/-- (11.8) `take_nths_00`: `take_nths 0 0 xs = xs`. -/
theorem take_nths_00 (xs : List α) : take_nths 0 0 xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: take_nths (2 ^ 0 - 1) 0 xs = x :: xs
    rw [show (2 : ℕ) ^ 0 - 1 = 0 from by norm_num, ih]

/-- (11.9) `take_nths_01_interleave`: interleaving the even and
    odd subsequences recovers the list. -/
theorem take_nths_01_interleave (xs : List α) :
    List.interleave (take_nths 0 1 xs) (take_nths 1 1 xs) = xs :=
  match xs with
  | [] => by simp [take_nths]
  | [_] => by simp [take_nths]
  | x :: y :: xs => by
    rw [take_nths_0_cons_cons, take_nths_1_cons_cons]
    simp only [List.interleave, take_nths_01_interleave xs]

/-- `take_nths` of a non-empty block is non-empty. -/
theorem take_nths_ne_nil {i k : ℕ} {xs : List α} (h : i < xs.length) :
    take_nths i k xs ≠ [] := by
  induction xs generalizing i <;> cases i <;> simp_all [take_nths]

/-- `take_nths` past the end of the list is empty. -/
theorem take_nths_eq_nil {i k : ℕ} {xs : List α} (h : xs.length ≤ i) :
    take_nths i k xs = [] := by
  induction xs generalizing i <;> cases i <;> simp_all [take_nths]

/-- (11.11) `take_nths_empty`: `take_nths i k xs = [] ↔
    xs.length ≤ i`. -/
theorem take_nths_empty (i k : ℕ) (xs : List α) :
    take_nths i k xs = [] ↔ xs.length ≤ i :=
  ⟨fun h => not_lt.1 fun hlt => take_nths_ne_nil hlt h, take_nths_eq_nil⟩

/-- (11.14) `length_take_nths`: the even and odd halves differ by
    at most one: their lengths are equal, or the even half has one
    more. -/
theorem length_take_nths (xs : List α) :
    (take_nths 0 1 xs).length = (take_nths 1 1 xs).length ∨
    (take_nths 0 1 xs).length = (take_nths 1 1 xs).length + 1 :=
  match xs with
  | [] => by simp [take_nths]
  | [_] => by simp [take_nths]
  | x :: y :: xs => by
    simpa [take_nths_0_cons_cons, take_nths_1_cons_cons] using length_take_nths xs

/-- (11.10) `take_nths_take_nths`: `take_nths i m (take_nths j n
    xs) = take_nths (i * 2 ^ n + j) (m + n) xs`. -/
theorem take_nths_take_nths (i m j n : ℕ) (xs : List α) :
    take_nths i m (take_nths j n xs) = take_nths (i * 2 ^ n + j) (m + n) xs := by
  have hm := Nat.two_pow_pos m
  have hn := Nat.two_pow_pos n
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases j with
    | succ j => exact ih i j
    | zero =>
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, take_nths, ih, Nat.pow_add, Nat.sub_mul, one_mul]
        have := Nat.le_mul_of_pos_left (2 ^ n) hm
        congr 2
        omega
      | succ i =>
        simp only [take_nths, ih, Nat.add_mul, one_mul, Nat.add_zero]
        rw [show i * 2 ^ n + 2 ^ n = (i * 2 ^ n + (2 ^ n - 1)) + 1 by omega]
        rfl

/-- (11.13) `take_nths_01_interleave'`: `take_nths` inverts `List.interleave`
(for the length condition of Braun siblings). -/
theorem take_nths_01_interleave' {xs ys : List α}
    (h : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    take_nths 0 1 (List.interleave xs ys) = xs
      ∧ take_nths 1 1 (List.interleave xs ys) = ys := by
  refine interleave_ind (P := fun xs ys =>
    (xs.length = ys.length ∨ xs.length = ys.length + 1) →
    take_nths 0 1 (List.interleave xs ys) = xs
      ∧ take_nths 1 1 (List.interleave xs ys) = ys) ?_ ?_ xs ys h
  · intro ys h
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (by simp at h; omega)
    simp [take_nths]
  · intro a xs ys ih h
    obtain ⟨h1, h2⟩ := ih (by simp only [List.length_cons] at h; omega)
    simp [take_nths, h1, h2]

/-- `braun_list t xs`: `t` is the Braun tree with list `xs`
(book §11.5.3). `Leaf` relates only to `[]`; a node relates to a
nonempty list whose head is the root and whose even/odd
subsequences relate to the children. -/
def braun_list : BinaryTree α → List α → Prop
  | nil, xs => xs = []
  | node x l r, xs =>
      xs ≠ [] ∧ xs.head? = some x ∧ braun_list l (take_nths 1 1 xs)
        ∧ braun_list r (take_nths 2 1 xs)

/-- The `braun_list` relation at a leaf: `braun_list Leaf xs ↔
    xs = []`. -/
theorem braun_list_leaf {xs : List α} : braun_list (Leaf : BinaryTree α) xs ↔ xs = [] :=
  Iff.rfl

/-- **Lemma 11.4.** `braun_list t xs ⟹ braun t ∧ xs = list t`
(`braun_list_eq` in `Array_Braun.thy`). -/
theorem braun_list_eq {t : BinaryTree α} {xs : List α} (h : braun_list t xs) :
    braun t ∧ xs = list t := by
  induction t generalizing xs with
  | nil => exact ⟨braun_leaf, h⟩
  | node a l r ihl ihr =>
    obtain ⟨_, hhead, hbl, hbr⟩ := h
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.1 hhead
    obtain ⟨hb1, hl1⟩ := ihl hbl
    obtain ⟨hb2, hl2⟩ := ihr hbr
    rw [take_nths_1_cons] at hl1
    rw [take_nths_2_cons] at hl2
    refine ⟨⟨?_, hb1, hb2⟩, ?_⟩
    · rw [← list_length, ← list_length, ← hl1, ← hl2]
      exact length_take_nths xs
    · rw [list, ← hl1, ← hl2, take_nths_01_interleave]

/-- Converse of Lemma 11.4: a Braun tree with list `xs` satisfies
`braun_list`. -/
theorem braun_list_of_braun {t : BinaryTree α} (h : braun t) {ys : List α}
    (hys : list t = ys) : braun_list t ys := by
  subst hys
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    obtain ⟨hsz, hbl, hbr⟩ := h
    rw [← list_length (t := l), ← list_length (t := r)] at hsz
    obtain ⟨h1, h2⟩ := take_nths_01_interleave' hsz
    refine ⟨by simp [list], by simp [list], ?_, ?_⟩
    · rw [list, take_nths_1_cons, h1]
      exact ihl hbl
    · rw [list, take_nths_2_cons, h2]
      exact ihr hbr

/-- `nodes ls xs rs`: the list of trees obtained by zipping `ls`,
`xs`, `rs` (book §11.5.3), padding a missing left or right child
with `Leaf` (`head?.getD Leaf`): `nodes [] [x] []` has length one.
Its length is `xs.length`. -/
def nodes : List (BinaryTree α) → List α → List (BinaryTree α) → List (BinaryTree α)
  | _, [], _ => []
  | ls, x :: xs, rs =>
      Node (ls.head?.getD Leaf) x (rs.head?.getD Leaf) :: nodes ls.tail xs rs.tail

/-- (11.15) `(nodes ls xs rs).length = xs.length`. -/
theorem length_nodes (ls : List (BinaryTree α)) (xs : List α) (rs : List (BinaryTree α)) :
    (nodes ls xs rs).length = xs.length := by
  induction xs generalizing ls rs <;> simp_all [nodes]

/-- `nthOrLeaf ts i`: the `i`-th tree of `ts`, or `Leaf` if out of
range: `(ts[i]?).getD Leaf`. -/
def nthOrLeaf (ts : List (BinaryTree α)) (i : ℕ) : BinaryTree α := (ts[i]?).getD Leaf

/-- (11.16) `nth_nodes`. At position `i`, map `xs[i]?` to the node with
that root and children `nthOrLeaf ls i` and `nthOrLeaf rs i`. The
book/Isabelle statement uses `xs ! i` (total `nth`,
no `Inhabited` needed); the Lean statement is therefore given with `getElem?`
and `Option.map` instead of `getElem!`, so it needs neither `[Inhabited α]`
nor the `i < |xs|` hypothesis (both sides are `none` when `i ≥ |xs|`). -/
theorem nth_nodes (ls : List (BinaryTree α)) (xs : List α) (rs : List (BinaryTree α)) (i : ℕ) :
    (nodes ls xs rs)[i]?
      = (xs[i]?).map (fun x => Node (nthOrLeaf ls i) x (nthOrLeaf rs i)) := by
  induction xs generalizing ls rs i with
  | nil => simp [nodes]
  | cons x xs ih => cases i <;> simp [nodes, nthOrLeaf, ih, List.head?_eq_getElem?]

/-- `brauns k xs`: the Braun trees on level `k` (book §11.5.3). Chops off
a prefix `ys` of length `min xs.length (2 ^ k)` from the input list,
recursively converts the remainder `zs` into the list `ts` of trees on
level `k+1`, and combines
them with `ys` via `nodes` (the first `2^k` trees of `ts` become left
children, the rest right children). The recursive result `ts` is bound
once with `let` and reused, so each level makes a single recursive call
(the cost model `Tbrauns` counts one recursive call per level). -/
def brauns : ℕ → List α → List (BinaryTree α)
  | _, [] => []
  | k, x :: xs' =>
      let ts := brauns (k + 1) ((x :: xs').drop (2 ^ k))
      nodes ts ((x :: xs').take (2 ^ k)) (ts.drop (2 ^ k))
termination_by _k xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  omega

/-- (11.17) `length_brauns`: `(brauns k xs).length =
    min xs.length (2 ^ k)`. -/
theorem brauns_length (k : ℕ) (xs : List α) :
    (brauns k xs).length = min xs.length (2 ^ k) := by
  cases xs <;> simp [brauns, length_nodes, Nat.min_comm]

/-- (11.12) `hd_take_nths`: the head of the `i`-th block is `xs[i]` (needed
for Theorem 11.5 below, so it is proved here rather than in §11.5.4). -/
theorem head_take_nths {i k : ℕ} {xs : List α} (h : i < xs.length) :
    (take_nths i k xs).head? = xs[i]? := by
  induction xs generalizing i <;> cases i <;> simp_all [take_nths]

-- Every slot i < 2^k has the same specification, even past the end of xs:
-- the missing tree is a leaf and its subsequence is empty.
private theorem braun_list_brauns (k : ℕ) (xs : List α) (i : ℕ) (hi : i < 2 ^ k) :
    braun_list (nthOrLeaf (brauns k xs) i) (take_nths i k xs) := by
  cases xs with
  | nil => simp [brauns, nthOrLeaf, take_nths, braun_list_leaf]
  | cons x xs =>
    rw [brauns, nthOrLeaf, nth_nodes, List.getElem?_take_of_lt hi]
    by_cases hx : i < (x :: xs).length
    · have ih := braun_list_brauns (k + 1) ((x :: xs).drop (2 ^ k))
      have hl := ih i (by rw [pow_succ]; omega)
      have hr := ih (2 ^ k + i) (by rw [pow_succ]; omega)
      rw [take_nths_drop] at hl hr
      rw [List.getElem?_eq_getElem hx]
      refine ⟨take_nths_ne_nil hx, ?_, ?_, ?_⟩
      · rw [head_take_nths hx, List.getElem?_eq_getElem hx]
      · rwa [take_nths_take_nths, show 1 * 2 ^ k + i = i + 2 ^ k by omega, Nat.add_comm 1 k]
      · rw [take_nths_take_nths, show 2 * 2 ^ k + i = 2 ^ k + i + 2 ^ k by omega, Nat.add_comm 1 k]
        simpa only [nthOrLeaf, List.getElem?_drop] using hr
    · rw [List.getElem?_eq_none (not_lt.mp hx), take_nths_eq_nil (not_lt.mp hx)]
      rfl
termination_by xs.length

/-- **Theorem 11.5.** `i < min |xs| 2^k ⟹ ∃ t, (brauns k xs)[i]? = some t ∧
braun_list t (take_nths i k xs)` (`brauns_correct` in `Array_Braun.thy`). -/
theorem brauns_correct {xs : List α} {k : ℕ} {i : ℕ}
    (hi : i < min xs.length (2 ^ k)) :
    ∃ t, (brauns k xs)[i]? = some t ∧ braun_list t (take_nths i k xs) := by
  have h := braun_list_brauns k xs i (lt_min_iff.mp hi).2
  have hlt : i < (brauns k xs).length := by rwa [brauns_length]
  rw [nthOrLeaf, List.getElem?_eq_getElem hlt] at h
  exact ⟨_, List.getElem?_eq_getElem hlt, h⟩

/-- `brauns1 xs`: the Braun tree with list `xs`
(called `brauns1` in the book). -/
def brauns1 (xs : List α) : BinaryTree α := (brauns 0 xs).head?.getD Leaf

/-- **Corollary 11.6.** `braun (brauns1 xs) ∧ list (brauns1 xs) = xs`
(from Theorem 11.5 with `i = k = 0`, Lemma 11.4, and (11.8)). -/
theorem brauns1_correct (xs : List α) :
    braun (brauns1 xs) ∧ list (brauns1 xs) = xs := by
  have h := braun_list_eq (braun_list_brauns 0 xs 0 one_pos)
  rw [take_nths_00, nthOrLeaf, ← List.head?_eq_getElem?] at h
  exact ⟨h.1, h.2.symm⟩

/-- Running time of `List.take`: one unit per element traversed, plus one
for the call itself (the book's cost model, Appendix B.4). -/
def Ttake (n : ℕ) (xs : List α) : ℕ := min n xs.length + 1

/-- Running time of `List.drop`: as `Ttake`. -/
def Tdrop (n : ℕ) (xs : List α) : ℕ := min n xs.length + 1

/-- Running time of `nodes`: one unit per element of `xs` traversed, plus
one for the call itself (the book's cost model, Appendix B.4). -/
def Tnodes : List (BinaryTree α) → List α → List (BinaryTree α) → ℕ
  | _, [], _ => 1
  | ls, _ :: xs, rs => 1 + Tnodes ls.tail xs rs.tail

/-- **(11.18)** `Tnodes ls xs rs = |xs| + 1`. -/
theorem Tnodes_eq (ls : List (BinaryTree α)) (xs : List α) (rs : List (BinaryTree α)) :
    Tnodes ls xs rs = xs.length + 1 := by
  induction xs generalizing ls rs <;> simp_all [Tnodes, Nat.add_comm]

/-- `Tbrauns k xs`: running time of `brauns k xs` (book §11.5.3.2). The
trailing `+ 1` is the cost of the dispatch itself. The recursive result
is bound once (as in `brauns`), so the recurrence counts a single
recursive call per level. -/
def Tbrauns : ℕ → List α → ℕ
  | _, [] => 1
  | k, x :: xs' =>
      let ts := brauns (k + 1) ((x :: xs').drop (2 ^ k))
      (Ttake (2 ^ k) (x :: xs') + Tdrop (2 ^ k) (x :: xs')
        + Tbrauns (k + 1) ((x :: xs').drop (2 ^ k))
        + Tdrop (2 ^ k) ts
        + Tnodes ts ((x :: xs').take (2 ^ k)) (ts.drop (2 ^ k))) + 1
termination_by _k xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  omega

/-- **Lemma 11.7.** `Tbrauns` is linear: `Tbrauns k xs ≤ 9 * (|xs| + 1)`.
Proof by induction on `|xs|`, using (11.17), (11.18), and `Ttake`/`Tdrop`.
Unfolding gives `3A + B + Tbrauns (k+1) zs + 5` with `A = min 2^k |xs|`
and `B = min 2^k |zs| ≤ A`; the cases `2^k ≤ |xs|` / `|xs| ≤ 2^k` then
close by arithmetic (`|zs| = |xs| - 2^k`, `|zs| = 0` respectively). -/
theorem Tbrauns_le (k : ℕ) (xs : List α) : Tbrauns k xs ≤ 9 * (xs.length + 1) := by
  cases xs with
  | nil => simp [Tbrauns]
  | cons x xs =>
    have hpow := Nat.two_pow_pos k
    have ih := Tbrauns_le (k + 1) ((x :: xs).drop (2 ^ k))
    simp only [Tbrauns, Ttake, Tdrop, Tnodes_eq, List.length_take, brauns_length,
      List.length_drop, List.length_cons] at ih ⊢
    omega
termination_by xs.length

end BraunTree
end Cslib.Algorithms.Lean
