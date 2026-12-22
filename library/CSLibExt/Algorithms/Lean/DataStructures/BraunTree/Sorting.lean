/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Priority_Queue_Braun/Sorting_Braun.thy` (Archive of Formal Proofs, entry
`Priority_Queue_Braun`, https://www.isa-afp.org/entries/Priority_Queue_Braun.html):
Copyright (c) Tobias Nipkow and Thomas Sewell. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow, Thomas Sewell
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Complete
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.PriorityQueue
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.ReplaceMin
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sorting with Braun-tree priority queues

Two sorting algorithms via Braun-tree priority queues.

Algorithm A: build a heap by repeated `insert` (`heapOfA`), extract
by merging the children (`listOfA` via `mergeHeaps`). Algorithm B: build a
heap bottom-up with `heapify` (`heapOfB`), extract by `delMin`
(`listOfB'`). Both produce the input as a sorted list
(`List.Pairwise (· ≤ ·)`) with the same multiset: `listOfA` needs the
heap hypothesis (`sorted_listOfA`), `listOfB'` needs `braun` and heap
(`sorted_listOfB`). `t_sortA` and `t_sortB` are the machine-checked
step-count bounds
(`T_heapOfA xs + tListOfA (heapOfA xs) ≤ 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 1)`
and
`T_heapOfB xs + tListOfB' (heapOfB xs) ≤ 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 3) + 1`),
via the `Nat.clog 2` log bounds and the `Complete` machinery
(`height_acomplete`, `braun_acomplete`).

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026), Chapter 16.

## Totality and statement style

* This module's `mergeHeaps` (Phase 2, Algorithm A) is a *different*
  function from `ReplaceMin.heapMerge` (which is `delMin2`'s helper)
  and from `FlexibleArray.flexMerge`; the three merges have distinct
  names.
* `heapify` is totalised with `heapify (n+1) [] = (Leaf, [])`, and
  `listOfB` / `tListOfB` are defined by fuel (the fuel is `numNodes t`);
  both totalisations are unreachable on the inputs the lemmas use
  (`n ≤ length xs` / `braun t`, which give
  `numNodes (delMin t) = numNodes t - 1`).
* `BraunTree.T_insert` is the insertion step count: its equations
  agree with the step-count equations up to `+1` commutation.
* `tSiftDown` and `tDelLeft` / `tDelMin` are *not*
  `BraunTree.T_siftDown` / `T_delLeft` / `T_delMin`: Sorting counts
  `tSiftDown (Node Leaf x Leaf) a Leaf = 2` (vs `T_siftDown = 1`)
  and `tDelLeft` counts 2 per level (vs `T_delLeft` 1). They are
  defined here as `tSiftDown`, `tDelLeft`, `tDelMin`.
  The counters in this module are intentionally different from
  `PriorityQueue`'s: `tSiftDown` charges 2 for a singleton left child,
  `tDelLeft` charges 2 per level, and `T_heapOfB` adds `xs.length`
  for the `heapify` input scan. Bounds are stated for the counter
  defined in this module.
  `tSiftDown`'s two remaining uncovered inputs
  (`Node Leaf x₁ r₁, a, Leaf` with `r₁` a `Node`, and the
  `Node (Node …) …, a, Leaf` gap) are totalised to `1`; both are
  Braun-impossible (the first unless `r₁ = Leaf`, where the
  `= 2` equation takes precedence), and `tSiftDown_height` proves
  those cases by contradiction from `braun`.
* `set_listOfA` / `set_listOfB` are stated as `Iff`s over `List.Mem`.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.BraunTree.Sorting

open BraunTree
open BinaryTree
open BraunTree.Complete




variable {α : Type u} [LinearOrder α]

omit [LinearOrder α] in
/-- `numNodes t = (msetTree t).card`. Used to get `size_heapOfA` from
    `mset_heapOfA`. -/
theorem size_eq_card_msetTree (t : BinaryTree α) :
    numNodes t = (msetTree t).card := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
      simp [numNodes, msetTree, ihl, ihr]

/-! ### Phase 1, Algorithm A: list to tree by repeated `insert` -/

/-- build a heap by repeated `insert`. -/
def heapOfA : List α → BinaryTree α
  | [] => Leaf
  | a :: as => insert a (heapOfA as)

/-- The heap built by repeated insertion satisfies the heap invariant. -/
theorem heap_heapOfA (xs : List α) : CartesianTree.HeapOrdered (heapOfA xs) := by
  induction xs with
  | nil => exact trivial
  | cons a as ih => exact heap_insert a ih

/-- The heap built by repeated insertion satisfies the Braun invariant. -/
theorem braun_heapOfA (xs : List α) : braun (heapOfA xs) := by
  induction xs with
  | nil => exact trivial
  | cons a as ih => exact braun_insert a ih

/-- The heap built by repeated insertion contains exactly the elements of the list. -/
theorem mset_heapOfA (xs : List α) :
    msetTree (heapOfA xs) = (xs : Multiset α) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      change msetTree (insert a (heapOfA as)) = ((a :: as : List α) : Multiset α)
      rw [mset_insert, ih]
      rfl

/-- The heap built by repeated insertion has as many elements as the list. -/
theorem size_heapOfA (xs : List α) : numNodes (heapOfA xs) = xs.length := by
  rw [size_eq_card_msetTree, mset_heapOfA]
  simp

/-- `insert` never decreases `height`. -/
theorem height_insert_ge {t : BinaryTree α} (x : α) :
    height t ≤ height (insert x t) := by
  induction t generalizing x with
  | nil => simp [insert, height]
  | node y l r ihl ihr =>
      simp only [insert]
      split_ifs with h
      · -- insert x (Node l y r) = Node (insert y r) x l
        -- height = max (height (insert y r)) (height l) + 1 ≥ height l + 1 ≥ ...
        have h1 : height r ≤ height (insert y r) := ihr y
        simp only [height]
        omega
      · have h1 : height r ≤ height (insert x r) := ihr x
        simp only [height]
        omega

/-- Time of building a heap by repeated `insert`, summed over the
    list, counting `T_insert` at each step. -/
def T_heapOfA : List α → ℕ
  | [] => 0
  | a :: as => T_insert a (heapOfA as) + T_heapOfA as

/-- The step count of building a heap by repeated insertion is at most
    the list length times the height plus one. -/
theorem T_heapOfA_bound (xs : List α) :
    T_heapOfA xs ≤ xs.length * (height (heapOfA xs) + 1) := by
  induction xs with
  | nil => simp [T_heapOfA]
  | cons x xs ih =>
      have h1 : T_insert x (heapOfA xs) ≤ height (heapOfA xs) + 1 :=
        T_insert_le x (heapOfA xs)
      have h2 : height (heapOfA xs) ≤ height (heapOfA (x :: xs)) :=
        height_insert_ge x
      simp only [T_heapOfA, List.length_cons]
      have hmul : (xs.length + 1) * (height (heapOfA xs) + 1) =
          xs.length * (height (heapOfA xs) + 1) + (height (heapOfA xs) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (xs.length + 1) * (height (heapOfA xs) + 1) ≤
          (xs.length + 1) * (height (heapOfA (x :: xs)) + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1)
      omega


/-! ### Phase 1, Algorithm B: `heapify` -/

/-- `heapify n xs` builds a heap from the first `n` elements of `xs`
    and returns the leftover list; see `heapify_correct` and
    `heapify_snd`. Totalised on `[]` for `n+1`. -/
def heapify : ℕ → List α → BinaryTree α × List α
  | 0, xs => (Leaf, xs)
  | (_ + 1), [] => (Leaf, [])
  | (n + 1), (x :: xs) =>
      let (l, ys) := heapify ((n + 1) / 2) xs
      let (r, zs) := heapify (n / 2) ys
      (siftDown l x r, zs)
termination_by n _ => n
decreasing_by all_goals omega

/-- For `heapify (n+1) (x :: xs)`, let `(l, ys) = heapify ((n+1)/2) xs`
    and `(r, zs) = heapify (n/2) ys`. The result is `(siftDown l x r, zs)`. -/
theorem heapify_succ_cons (n : ℕ) (x : α) (xs : List α) :
    heapify (n + 1) (x :: xs) =
      let (l, ys) := heapify ((n + 1) / 2) xs
      let (r, zs) := heapify (n / 2) ys
      (siftDown l x r, zs) := by
  simp [heapify]

/-- `heapify` leaves `xs.drop n` unconsumed: `(heapify n xs).2 = xs.drop n`
    when `n ≤ xs.length`, proved by strong induction on `length xs`. -/
theorem heapify_snd : ∀ (n : ℕ) (xs : List α), n ≤ xs.length →
    (heapify n xs).2 = xs.drop n := by
  suffices H : ∀ (m : ℕ) (n : ℕ) (xs : List α), xs.length = m → n ≤ xs.length →
      (heapify n xs).2 = xs.drop n by
    intro n xs hn
    exact H xs.length n xs rfl hn
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro n xs hlen hn
      cases n with
      | zero => simp [heapify]
      | succ n' =>
          cases xs with
          | nil => simp at hn
          | cons x xs' =>
              have hlencons : (x :: xs').length = xs'.length + 1 := rfl
              have hlen' : xs'.length + 1 = m := hlen
              have hn' : n' ≤ xs'.length := by omega
              have h1le : (n' + 1) / 2 ≤ xs'.length := by omega
              have h1 : (heapify ((n' + 1) / 2) xs').2 = xs'.drop ((n' + 1) / 2) := by
                apply ih xs'.length (by omega) ((n' + 1) / 2) xs' rfl h1le
              cases h1eq : heapify ((n' + 1) / 2) xs' with
              | mk l ys =>
                  have hys : ys = xs'.drop ((n' + 1) / 2) := by
                    have := h1
                    rw [h1eq] at this
                    exact this
                  have hyslen : ys.length = xs'.length - (n' + 1) / 2 := by
                    rw [hys, List.length_drop]
                  have h2le : n' / 2 ≤ ys.length := by omega
                  have h2 : (heapify (n' / 2) ys).2 = ys.drop (n' / 2) := by
                    apply ih ys.length (by omega) (n' / 2) ys rfl h2le
                  rw [heapify_succ_cons, h1eq]
                  dsimp only
                  rw [h2]
                  simp only [List.drop_succ_cons]
                  rw [hys, List.drop_drop]
                  have hdiv : (n' + 1) / 2 + n' / 2 = n' := by omega
                  rw [hdiv]

/-- Tuple form of `heapify_snd`: if `heapify n xs = (t, ys)` and
    `n ≤ xs.length`, then `ys = xs.drop n`. Used only inside this
    module's induction proofs. -/
private theorem heapify_snd_tup {n : ℕ} {xs : List α} {t : BinaryTree α} {ys : List α}
    (h : heapify n xs = (t, ys)) (hn : n ≤ xs.length) : ys = xs.drop n := by
  have h2 := heapify_snd n xs hn
  rw [h] at h2
  exact h2

/-- Correctness of the `heapify` construction: if `heapify n xs = (t, ys)`
    and `n ≤ xs.length`, then `numNodes t = n`, `CartesianTree.HeapOrdered t`, `braun t`, and
    `msetTree t` is the multiset of `xs.take n`. Proved by strong
    induction on `n`. -/
theorem heapify_correct : ∀ (n : ℕ) (xs : List α),
    n ≤ xs.length → ∀ (t : BinaryTree α) (ys : List α),
    heapify n xs = (t, ys) →
    numNodes t = n ∧ CartesianTree.HeapOrdered t ∧ braun t ∧
      msetTree t = (xs.take n : Multiset α) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro xs hn t ys hheap
      cases n with
      | zero =>
          have : heapify 0 xs = (Leaf, xs) := by simp [heapify]
          rw [this] at hheap
          simp only [Prod.mk.injEq] at hheap
          obtain ⟨rfl, rfl⟩ := hheap
          refine ⟨rfl, trivial, trivial, ?_⟩
          simp [msetTree]
      | succ n' =>
          cases xs with
          | nil => simp at hn
          | cons x xs' =>
              have hlencons : (x :: xs').length = xs'.length + 1 := rfl
              have hn' : n' ≤ xs'.length := by omega
              have h1le : (n' + 1) / 2 ≤ xs'.length := by omega
              cases h1eq : heapify ((n' + 1) / 2) xs' with
              | mk t1 ys1 =>
                  have hys : ys1 = xs'.drop ((n' + 1) / 2) :=
                    heapify_snd_tup h1eq h1le
                  have hyslen : ys1.length = xs'.length - (n' + 1) / 2 := by
                    rw [hys, List.length_drop]
                  have h2le : n' / 2 ≤ ys1.length := by omega
                  cases h2eq : heapify (n' / 2) ys1 with
                  | mk t2 ys2 =>
                      have hheap' : heapify (n' + 1) (x :: xs') =
                          (siftDown t1 x t2, ys2) := by
                        rw [heapify_succ_cons, h1eq]
                        dsimp only
                        rw [h2eq]
                      rw [hheap'] at hheap
                      simp only [Prod.mk.injEq] at hheap
                      obtain ⟨rfl, rfl⟩ := hheap
                      have ih1 := ih ((n' + 1) / 2) (by omega) xs' h1le t1 ys1 h1eq
                      have ih2 := ih (n' / 2) (by omega) ys1 h2le t2 ys2 h2eq
                      obtain ⟨hsz1, hhp1, hbr1, hms1⟩ := ih1
                      obtain ⟨hsz2, hhp2, hbr2, hms2⟩ := ih2
                      have hbraunNode : braun (Node t1 x t2) := by
                        rw [braun_node]
                        refine ⟨?_, hbr1, hbr2⟩
                        omega
                      have htake : (xs'.take ((n' + 1) / 2) : Multiset α) +
                          (ys1.take (n' / 2) : Multiset α) =
                          (xs'.take n' : Multiset α) := by
                        have hdiv : (n' + 1) / 2 + n' / 2 = n' := by omega
                        have htake' : xs'.take n' =
                            xs'.take ((n' + 1) / 2) ++ ys1.take (n' / 2) := by
                          conv_lhs => rw [← hdiv]
                          rw [List.take_add, ← hys]
                        rw [htake']
                        simp
                      refine ⟨?_, heap_siftDown hbraunNode hhp1 hhp2,
                        braun_siftDown hbraunNode, ?_⟩
                      · rw [size_siftDown hbraunNode]
                        omega
                      · rw [mset_siftDown hbraunNode, hms1, hms2]
                        have hrhs : (((x :: xs').take (n' + 1) : List α) : Multiset α) =
                            {x} + ((xs'.take n') : Multiset α) := by simp
                        rw [hrhs, ← htake]

/-- The heap built by `heapify` satisfies the Braun invariant, when
    `n ≤ xs.length`: `heapify n xs` takes the first `n` elements of
    `xs`. Without the premise the claim is false (e.g. `heapify 4
    [1, 2, 3]` builds a left-heavy tree). -/
theorem braun_heapify {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    braun (heapify n xs).1 := by
  cases h : heapify n xs with
  | mk t ys =>
      have hc := heapify_correct n xs hn t ys h
      exact hc.2.2.1

/-- The heap built by `heapify` satisfies the heap invariant, when `n ≤ xs.length`. -/
theorem heap_heapify {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    CartesianTree.HeapOrdered (heapify n xs).1 := by
  cases h : heapify n xs with
  | mk t ys =>
      have hc := heapify_correct n xs hn t ys h
      exact hc.2.1

/-- The heap built by `heapify` contains exactly the elements taken
    from the list: `msetTree (heapify n xs).1` is the multiset of
    `xs.take n`, when `n ≤ xs.length`. -/
theorem mset_heapify {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    msetTree (heapify n xs).1 = (xs.take n : Multiset α) := by
  cases h : heapify n xs with
  | mk t ys =>
      have hc := heapify_correct n xs hn t ys h
      exact hc.2.2.2

/-! ### Phase 1, Algorithm B: running time of `heapify` -/


/-- Step-counting sift-down (Sorting version; see header). The extra
    fourth equation (`Node Leaf x₁ r₁, a, Leaf -> 1`) totalises an input
    left uncovered by the other equations; it is Braun-impossible unless
    `r₁ = Leaf`, where the second equation (`= 2`) takes precedence. The
    fifth equation (`Node (Node …) …, a, Leaf -> 1`) totalises the
    remaining Braun-impossible gap. -/
def tSiftDown : BinaryTree α → α → BinaryTree α → ℕ
  | Leaf, _, _ => 1
  | Node Leaf _ Leaf, _, Leaf => 2
  | Node l₁ x₁ r₁, a, Node l₂ x₂ r₂ =>
      if a ≤ x₁ ∧ a ≤ x₂ then 1
      else if x₁ ≤ x₂ then 1 + tSiftDown l₁ a r₁
      else 1 + tSiftDown l₂ a r₂
  | Node Leaf _x₁ _r₁, _a, Leaf => 1
  | Node (Node _l₁ _x₁ _r₁) _x₂ _r₂, _a, Leaf => 1
termination_by l _ r => numNodes l + numNodes r
decreasing_by all_goals simp only [numNodes]; omega

/-- `tSiftDown l x r ≤ height (Node l x r)` when `Node l x r` is `braun`:
    Sorting's sift-down step count is bounded by the height of the node
    it rebuilds. -/
theorem tSiftDown_height {l : BinaryTree α} {x : α} {r : BinaryTree α}
    (hb : braun (Node l x r)) : tSiftDown l x r ≤ height (Node l x r) := by
  induction l, x, r using tSiftDown.induct with
  | case1 x_elem r => simp [tSiftDown, height]
  | case2 a_elem x_elem => simp [tSiftDown, height]
  | case3 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle => simp [tSiftDown, height, hle]
  | case4 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle h12 ih =>
      have hbraun1 : braun (Node l₁ a_elem r₁) := by
        obtain ⟨_, hbl, _⟩ := hb
        exact ReplaceMin.braun_node_root_irrel.mp hbl
      have h1 := ih hbraun1
      simp only [tSiftDown, hle, h12, ite_false, ite_true]
      simp only [height] at h1 ⊢
      omega
  | case5 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle h12 ih =>
      have hbraun2 : braun (Node l₂ a_elem r₂) := by
        obtain ⟨_, _, hbr⟩ := hb
        exact ReplaceMin.braun_node_root_irrel.mp hbr
      have h1 := ih hbraun2
      simp only [tSiftDown, hle, h12, ite_false]
      simp only [height] at h1 ⊢
      omega
  | case6 x₁ r₁ a_elem =>
      cases r₁ with
      | nil => simp [tSiftDown, height]
      | node x₁' l₁' r₁' =>
          exfalso
          rw [braun_node] at hb
          simp only [numNodes] at hb
          omega
  | case7 x₂ x₁ l₁ r₁ r₂ a_elem =>
      exfalso
      rw [braun_node] at hb
      simp only [numNodes] at hb
      omega

/-- Sifting down does not increase the height: `height (siftDown l x r) ≤ height (Node l x r)`
    when `Node l x r` is `braun`. -/
theorem siftDown_height {l : BinaryTree α} {x : α} {r : BinaryTree α}
    (hb : braun (Node l x r)) :
    height (siftDown l x r) ≤ height (Node l x r) := by
  induction l, x, r using siftDown.induct with
  | case1 x_elem r => simp [siftDown, height]
  | case2 x₀ a_sub x_elem hle =>
      simp only [siftDown]
      split_ifs
      simp [height]
  | case3 x₀ a_sub x_elem hle =>
      simp only [siftDown]
      split_ifs
      simp [height]
  | case4 x₂ x₁ l₁ r₁ r₂ a_elem hle =>
      exfalso
      rw [braun_node] at hb
      simp only [numNodes] at hb
      omega
  | case5 x₂ x₁ l₁ r₁ r₂ a_elem hle ih =>
      exfalso
      rw [braun_node] at hb
      simp only [numNodes] at hb
      omega
  | case6 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle => simp [siftDown, height, hle]
  | case7 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle h12 ih =>
      have hbraun1 : braun (Node l₁ a_elem r₁) := by
        obtain ⟨_, hbl, _⟩ := hb
        rw [braun_node] at hbl
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      have h1 := ih hbraun1
      simp only [siftDown, hle, h12, ite_false, ite_true]
      simp only [height] at h1 ⊢
      omega
  | case8 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle h12 ih =>
      have hbraun2 : braun (Node l₂ a_elem r₂) := by
        obtain ⟨_, _, hbr⟩ := hb
        rw [braun_node] at hbr
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      have h1 := ih hbraun2
      simp only [siftDown, hle, h12, ite_false]
      simp only [height] at h1 ⊢
      omega

/-- `T_heapOfA xs ≤ xs.length * (Nat.clog 2 (xs.length + 1) + 1)`:
    building the insertion heap costs at most one height-plus-one step
    per element, with the height in `Nat.clog 2` form via
    `height_acomplete` and `braun_acomplete`. -/
theorem T_heapOfA_log_bound (xs : List α) :
    T_heapOfA xs ≤ xs.length * (Nat.clog 2 (xs.length + 1) + 1) := by
  have hbound := T_heapOfA_bound xs
  have hheight : height (heapOfA xs) = Nat.clog 2 (xs.length + 1) := by
    have hac : acomplete (heapOfA xs) := braun_acomplete (braun_heapOfA xs)
    have h := height_acomplete hac
    rw [size_heapOfA] at h
    exact h
  rw [hheight] at hbound
  exact hbound
/-- Time of `heapify`: 1 for the base cases, otherwise 1 plus the
    step counts of the two recursive `heapify` calls plus the
    `tSiftDown` cost of the sift-down step. -/
def tHeapify : ℕ → List α → ℕ
  | 0, _ => 1
  | (_ + 1), [] => 1
  | (n + 1), (x :: xs) =>
      let (l, ys) := heapify ((n + 1) / 2) xs
      let (r, zs) := heapify (n / 2) ys
      1 + tHeapify ((n + 1) / 2) xs + tHeapify (n / 2) ys + tSiftDown l x r
termination_by n _ => n
decreasing_by all_goals omega

/-- Step-count bound for `heapify`, proved by strong induction on `n`:
    `tHeapify n xs + height (heapify n xs).1 ≤ 5 * n + 1` when
    `n ≤ xs.length`. It is the bound itself, not an induction
    principle; `t_heapify_bound` drops the height term. -/
theorem t_heapify_induct : ∀ (n : ℕ) (xs : List α), n ≤ xs.length →
    tHeapify n xs + height (heapify n xs).1 ≤ 5 * n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro xs hn
      cases n with
      | zero =>
          simp [tHeapify, heapify]
      | succ n' =>
          cases xs with
          | nil => simp at hn
          | cons x xs' =>
              have hlencons : (x :: xs').length = xs'.length + 1 := rfl
              have hn' : n' ≤ xs'.length := by omega
              have h1le : (n' + 1) / 2 ≤ xs'.length := by omega
              cases h1eq : heapify ((n' + 1) / 2) xs' with
              | mk l ys =>
                  have hys : ys = xs'.drop ((n' + 1) / 2) :=
                    heapify_snd_tup h1eq h1le
                  have hyslen : ys.length = xs'.length - (n' + 1) / 2 := by
                    rw [hys, List.length_drop]
                  have h2le : n' / 2 ≤ ys.length := by omega
                  cases h2eq : heapify (n' / 2) ys with
                  | mk r zs =>
                      have hbraun : braun (Node l x r) := by
                        have hc1 := heapify_correct ((n' + 1) / 2) xs' h1le l ys h1eq
                        have hc2 := heapify_correct (n' / 2) ys h2le r zs h2eq
                        rw [braun_node]
                        refine ⟨?_, hc1.2.2.1, hc2.2.2.1⟩
                        omega
                      have ih1 := ih ((n' + 1) / 2) (by omega) xs' h1le
                      have ih2 := ih (n' / 2) (by omega) ys h2le
                      rw [h1eq] at ih1
                      rw [h2eq] at ih2
                      dsimp only at ih1 ih2
                      have hts : tSiftDown l x r ≤ height l + 1 := by
                        have h1 := tSiftDown_height hbraun
                        rw [braun_height_eq hbraun] at h1
                        omega
                      have hsh : height (siftDown l x r) ≤ height r + 2 := by
                        have h1 := siftDown_height hbraun
                        have h2 := braun_height_eq hbraun
                        have h3 := braun_height_l_le hbraun
                        omega
                      have ht : tHeapify (n' + 1) (x :: xs') =
                          1 + tHeapify ((n' + 1) / 2) xs' + tHeapify (n' / 2) ys +
                            tSiftDown l x r := by
                        simp [tHeapify, h1eq, h2eq]
                      have hhep : (heapify (n' + 1) (x :: xs')).1 = siftDown l x r := by
                        rw [heapify_succ_cons, h1eq]
                        dsimp only
                        rw [h2eq]
                      rw [ht, hhep]
                      omega

/-- Step-count bound for `heapify`: `tHeapify n xs ≤ 5 * n + 1` when `n ≤ xs.length`. -/
theorem t_heapify_bound {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    tHeapify n xs ≤ 5 * n + 1 := by
  have h := t_heapify_induct n xs hn
  omega

/-! ### Phase 2, Algorithm A: `mergeHeaps` and `listOfA` -/

/-- `mergeHeaps` for extraction (Algorithm A): merge two heaps by comparing
    roots. The result is a heap whenever both arguments are heaps
    (`mergeHeaps_heap`), and the numNodes, height and multiset bounds
    (`mergeHeaps_size`, `mergeHeaps_height`, `mset_mergeHeaps_sort`) need
    no shape hypothesis on the arguments. That is the distinction from
    `ReplaceMin.heapMerge`, whose multiset theorem (`mset_merge`) is
    stated for the children of a `braun` node: `heapMerge` also keeps
    both children's elements (their multisets sum), and it is the
    enclosing deletion, `delMin2`, that drops the parent root. -/
def mergeHeaps : BinaryTree α → BinaryTree α → BinaryTree α
  | Leaf, r => r
  | l, Leaf => l
  | Node l₁ a₁ r₁, Node l₂ a₂ r₂ =>
      if a₁ ≤ a₂ then Node (mergeHeaps l₁ r₁) a₁ (Node l₂ a₂ r₂)
      else Node (Node l₁ a₁ r₁) a₂ (mergeHeaps l₂ r₂)
termination_by l r => numNodes l + numNodes r
decreasing_by all_goals simp only [numNodes]; omega

/-- The numNodes of a mergeHeaps is the sum of the sizes. -/
theorem mergeHeaps_size (l r : BinaryTree α) :
    numNodes (mergeHeaps l r) = numNodes l + numNodes r := by
  induction l, r using mergeHeaps.induct with
  | case1 r => simp [mergeHeaps, numNodes]
  | case2 l => simp [mergeHeaps, numNodes]
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_true]
      simp only [numNodes]
      omega
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_false]
      simp only [numNodes]
      omega

/-- The element set of a mergeHeaps is the union of the element sets. -/
theorem set_mergeHeaps (l r : BinaryTree α) :
    {y | y ∈ mergeHeaps l r} = {y | y ∈ l} ∪ {y | y ∈ r} := by
  induction l, r using mergeHeaps.induct with
  | case1 r => simp [mergeHeaps]
  | case2 l => simp [mergeHeaps]
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_true]
      ext y
      have hmerge : y ∈ mergeHeaps l₁ r₁ ↔ y ∈ l₁ ∨ y ∈ r₁ := by
        simpa using Set.ext_iff.mp ih y
      simp [hmerge]
      tauto
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_false]
      ext y
      have hmerge : y ∈ mergeHeaps l₂ r₂ ↔ y ∈ l₂ ∨ y ∈ r₂ := by
        simpa using Set.ext_iff.mp ih y
      simp [hmerge]
      tauto

/-- The multiset of a mergeHeaps is the sum of the multisets. -/
theorem mset_mergeHeaps_sort (l r : BinaryTree α) :
    msetTree (mergeHeaps l r) = msetTree l + msetTree r := by
  induction l, r using mergeHeaps.induct with
  | case1 r => simp [mergeHeaps, msetTree]
  | case2 l => simp [mergeHeaps, msetTree]
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_true]
      have m1 : msetTree (Node (mergeHeaps l₁ r₁) a₁ (Node l₂ a₂ r₂))
          = {a₁} + msetTree (mergeHeaps l₁ r₁) + msetTree (Node l₂ a₂ r₂) := rfl
      rw [m1, ih]
      have m2 : msetTree (Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [m2, m3]
      ac_rfl
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_false]
      have m1 : msetTree (Node (Node l₁ a₁ r₁) a₂ (mergeHeaps l₂ r₂))
          = {a₂} + msetTree (Node l₁ a₁ r₁) + msetTree (mergeHeaps l₂ r₂) := rfl
      rw [m1, ih]
      have m2 : msetTree (Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [m2, m3]
      ac_rfl

/-- Merging two heaps yields a heap:
    `CartesianTree.HeapOrdered (mergeHeaps l r)` when
    `CartesianTree.HeapOrdered l` and `CartesianTree.HeapOrdered r`, with
    no `braun` hypothesis. -/
theorem mergeHeaps_heap {l r : BinaryTree α} (hl : CartesianTree.HeapOrdered l)
    (hr : CartesianTree.HeapOrdered r) :
    CartesianTree.HeapOrdered (mergeHeaps l r) := by
  induction l, r using mergeHeaps.induct with
  | case1 r => simpa [mergeHeaps] using hr
  | case2 l => simpa [mergeHeaps] using hl
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      have hhl : CartesianTree.HeapOrdered (Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hih : CartesianTree.HeapOrdered (mergeHeaps l₁ r₁) := ih hhl1 hhr1
      have hmerge : mergeHeaps (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (mergeHeaps l₁ r₁) a₁ (Node l₂ a₂ r₂) := by
        simp [mergeHeaps, hle]
      rw [hmerge, heap_node]
      refine ⟨?_, ?_, hih, hr⟩
      · intro y hy
        have hy' : y ∈ msetTree (mergeHeaps l₁ r₁) := hy
        rw [mset_mergeHeaps_sort] at hy'
        simp only [Multiset.mem_add] at hy'
        rcases hy' with hy1 | hy1
        · exact heap_root_le hl y (by
            rw [show msetTree (Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy1))))
        · exact heap_root_le hl y (by
            rw [show msetTree (Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy1))
      · intro y hy
        exact le_trans hle (heap_root_le hr y hy)
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      have hhl : CartesianTree.HeapOrdered (Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hhr : CartesianTree.HeapOrdered (Node l₂ a₂ r₂) := hr
      rw [heap_node] at hhr
      obtain ⟨_, _, hhr1, hhr2⟩ := hhr
      have hih : CartesianTree.HeapOrdered (mergeHeaps l₂ r₂) := ih hhr1 hhr2
      have hmerge : mergeHeaps (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (Node l₁ a₁ r₁) a₂ (mergeHeaps l₂ r₂) := by
        simp [mergeHeaps, hle]
      rw [hmerge, heap_node]
      refine ⟨?_, ?_, hl, hih⟩
      · intro y hy
        exact le_trans (le_of_lt (lt_of_not_ge hle)) (heap_root_le hl y hy)
      · intro y hy
        have hy' : y ∈ msetTree (mergeHeaps l₂ r₂) := hy
        rw [mset_mergeHeaps_sort] at hy'
        simp only [Multiset.mem_add] at hy'
        rcases hy' with hy1 | hy1
        · exact heap_root_le hr y (by
            rw [show msetTree (Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy1))))
        · exact heap_root_le hr y (by
            rw [show msetTree (Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy1))

/-- Extract by repeatedly merging children: `listOfA Leaf = []` and
    `listOfA (Node l a r) = a :: listOfA (mergeHeaps l r)` — emit the root,
    mergeHeaps the children, and repeat. Well-founded on `numNodes t`, since
    `numNodes (mergeHeaps l r) = numNodes l + numNodes r`. -/
def listOfA : BinaryTree α → List α
  | nil => []
  | node a l r => a :: listOfA (mergeHeaps l r)
termination_by t => numNodes t
decreasing_by simp only [mergeHeaps_size, numNodes]; omega

/-- `listOfA (Node l a r) = a :: listOfA (mergeHeaps l r)`. -/
theorem listOfA_node (l : BinaryTree α) (a : α) (r : BinaryTree α) :
    listOfA (Node l a r) = a :: listOfA (mergeHeaps l r) := by
  simp [listOfA]

/-- Extraction by repeated merging, at the level of element sets:
    `y ∈ listOfA t ↔ y ∈ t`, for every `t`, proved by strong
    induction on `numNodes t`. Stated as an `Iff` over `List.Mem`
    (the List→Set coercion is not in scope with this file's narrow
    imports). -/
theorem set_listOfA : ∀ (t : BinaryTree α) (y : α),
    y ∈ listOfA t ↔ y ∈ t := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil =>
          intro y
          simp [listOfA]
      | node a l r =>
          intro y
          have hlt : numNodes (mergeHeaps l r) < m := by
            have hms := mergeHeaps_size l r
            have : numNodes (Node l a r) = m := h
            simp only [numNodes] at this ⊢
            omega
          have h1 := ih (numNodes (mergeHeaps l r)) hlt (mergeHeaps l r) rfl
          rw [listOfA_node]
          simp only [List.mem_cons]
          have hmerge : y ∈ mergeHeaps l r ↔ y ∈ l ∨ y ∈ r := by
            simpa using Set.ext_iff.mp (set_mergeHeaps l r) y
          rw [h1 y, hmerge]
          simp
          tauto

/-- Extraction by repeated merging preserves the multiset, for every `t` and with no hypotheses,
    by strong induction on `numNodes t`. -/
theorem mset_listOfA : ∀ (t : BinaryTree α), ((listOfA t : List α) : Multiset α) = msetTree t := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil => simp [listOfA, msetTree]
      | node a l r =>
          have hlt : numNodes (mergeHeaps l r) < m := by
            have : numNodes (Node l a r) = m := h
            have hms := mergeHeaps_size l r
            simp only [numNodes] at this ⊢
            omega
          have h1 := ih (numNodes (mergeHeaps l r)) hlt (mergeHeaps l r) rfl
          rw [mset_mergeHeaps_sort] at h1
          have m1 : msetTree (Node l a r) = {a} + msetTree l + msetTree r := rfl
          rw [listOfA_node, m1]
          have hcoe : ((a :: listOfA (mergeHeaps l r) : List α) : Multiset α) =
              {a} + ((listOfA (mergeHeaps l r) : List α) : Multiset α) := by simp
          rw [hcoe, h1]
          ac_rfl

/-- Extraction by repeated merging produces a sorted list:
    `List.Pairwise (· ≤ ·) (listOfA t)` when `CartesianTree.HeapOrdered t`, with no `braun`
    hypothesis, by strong induction on `numNodes t`. -/
theorem sorted_listOfA : ∀ (t : BinaryTree α), CartesianTree.HeapOrdered t →
    List.Pairwise (· ≤ ·) (listOfA t) := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil => intro _; simp [listOfA]
      | node a l r =>
          intro ht
          have htNode : CartesianTree.HeapOrdered (Node l a r) := ht
          rw [heap_node] at ht
          obtain ⟨_, _, htl, htr⟩ := ht
          rw [listOfA_node]
          refine List.pairwise_cons.mpr ⟨?_, ?_⟩
          · intro b hb
            have hb' : b ∈ mergeHeaps l r := by
              have hs := set_listOfA (mergeHeaps l r) b
              exact hs.mp hb
            have hmerge : b ∈ mergeHeaps l r ↔ b ∈ l ∨ b ∈ r := by
              simpa using Set.ext_iff.mp (set_mergeHeaps l r) b
            rcases hmerge.mp hb' with hb1 | hb1
            · exact heap_root_le htNode b (mem_msetTree.mp (by simp [hb1]))
            · exact heap_root_le htNode b (mem_msetTree.mp (by simp [hb1]))
          · have hlt : numNodes (mergeHeaps l r) < m := by
              have hms := mergeHeaps_size l r
              have : numNodes (Node l a r) = m := h
              simp only [numNodes] at this ⊢
              omega
            exact ih (numNodes (mergeHeaps l r)) hlt (mergeHeaps l r) rfl (mergeHeaps_heap htl htr)

/-- The list produced by Algorithm A is sorted. -/
theorem sortedA (xs : List α) :
    List.Pairwise (· ≤ ·) (listOfA (heapOfA xs)) :=
  sorted_listOfA (heapOfA xs) (heap_heapOfA xs)

/-- Algorithm A preserves the multiset. -/
theorem msetA (xs : List α) :
    ((listOfA (heapOfA xs) : List α) : Multiset α) = (xs : Multiset α) := by
  rw [mset_listOfA, mset_heapOfA]

/-- Height bound for merging two heaps: `height (mergeHeaps l r) ≤ max (height l) (height r) + 1`,
    for all `l`, `r`, with no hypotheses. -/
theorem mergeHeaps_height (l r : BinaryTree α) :
    height (mergeHeaps l r) ≤ max (height l) (height r) + 1 := by
  induction l, r using mergeHeaps.induct with
  | case1 r => simp [mergeHeaps, height]
  | case2 l => simp [mergeHeaps, height]
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_true]
      simp only [height]
      have h1 := ih
      omega
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [mergeHeaps, hle, ite_false]
      simp only [height]
      have h1 := ih
      omega

/-- Step count of `mergeHeaps`: 0 when either argument is `Leaf`,
    otherwise 1 plus the step count of the recursive mergeHeaps into one
    child. -/
def tMergeHeaps : BinaryTree α → BinaryTree α → ℕ
  | Leaf, _ => 0
  | _, Leaf => 0
  | Node l₁ a₁ r₁, Node l₂ a₂ r₂ =>
      if a₁ ≤ a₂ then 1 + tMergeHeaps l₁ r₁ else 1 + tMergeHeaps l₂ r₂
termination_by l r => numNodes l + numNodes r
decreasing_by all_goals simp only [numNodes]; omega

/-- Step count of extraction by merging: 0 on `Leaf`, otherwise
    1 plus the `tMergeHeaps` cost plus the step count of extracting from
    the merged children. Well-founded on `numNodes t`. -/
def tListOfA : BinaryTree α → ℕ
  | nil => 0
  | node a l r => 1 + tMergeHeaps l r + tListOfA (mergeHeaps l r)
termination_by t => numNodes t
decreasing_by simp only [mergeHeaps_size, numNodes]; omega

/-- The step count of merging is at most the maximum height. -/
theorem tMergeHeaps_height (l r : BinaryTree α) :
    tMergeHeaps l r ≤ max (height l) (height r) := by
  induction l, r using tMergeHeaps.induct with
  | case1 r => simp [tMergeHeaps]
  | case2 l => simp [tMergeHeaps]
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [tMergeHeaps, hle, ite_true]
      have h1 := ih
      simp only [height] at *
      omega
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      simp only [tMergeHeaps, hle, ite_false]
      have h1 := ih
      simp only [height] at *
      omega

/-- Step-count bound for extraction by merging, proved by strong
    induction on `numNodes t`: if `height t ≤ n` then `tListOfA t ≤ 2 * n * numNodes t`,
    for every `t`, with no `braun` / `CartesianTree.HeapOrdered` hypothesis. It is the bound
    itself, not an induction principle; `tListOfA_bound` instantiates it
    at `n = height t`. -/
theorem tListOfA_induct : ∀ (t : BinaryTree α) (n : ℕ),
    height t ≤ n → tListOfA t ≤ 2 * n * numNodes t := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil => simp [tListOfA]
      | node a l r =>
          intro n hn
          have ht : tListOfA (Node l a r)
              = 1 + tMergeHeaps l r + tListOfA (mergeHeaps l r) := by
            simp [tListOfA]
          have hmh : height (mergeHeaps l r) ≤ height (Node l a r) := by
            have h1 := mergeHeaps_height l r
            simp only [height] at h1 ⊢
            omega
          have hlt : numNodes (mergeHeaps l r) < m := by
            have : numNodes (Node l a r) = m := h
            have hms := mergeHeaps_size l r
            simp only [numNodes] at this ⊢
            omega
          have hih := ih (numNodes (mergeHeaps l r)) hlt (mergeHeaps l r) rfl n (le_trans hmh hn)
          have htm := tMergeHeaps_height l r
          simp only [height] at hn
          have hexp : 2 * n * m = 2 * n * numNodes (mergeHeaps l r) + 2 * n := by
            have hms := mergeHeaps_size l r
            have hsz2 : numNodes (Node l a r) = numNodes l + numNodes r + 1 := rfl
            have hm : m = numNodes (mergeHeaps l r) + 1 := by
              simp only [Node] at hsz2
              omega
            rw [hm]
            ring
          rw [ht, hexp]
          omega

/-- Step-count bound for extraction by merging: `tListOfA t ≤ 2 * height t * numNodes t`, for every
    `t`. -/
theorem tListOfA_bound (t : BinaryTree α) :
    tListOfA t ≤ 2 * height t * numNodes t :=
  tListOfA_induct t (height t) le_rfl

/-- `O(n log n)` step-count bound for whole extraction by merging on
    `braun` trees: `tListOfA t ≤ 2 * Nat.clog 2 (numNodes t + 1) * numNodes t`
    when `braun t`, via `height_acomplete`. The bound is linearithmic
    in `numNodes t`, not logarithmic: it charges at least one step per
    emitted element. -/
theorem tListOfA_log_bound (t : BinaryTree α) (hb : braun t) :
    tListOfA t ≤ 2 * Nat.clog 2 (numNodes t + 1) * numNodes t := by
  have hbound := tListOfA_bound t
  have hheight : height t = Nat.clog 2 (numNodes t + 1) := by
    have hac : acomplete t := braun_acomplete hb
    have h := height_acomplete hac
    exact h
  rw [hheight] at hbound
  exact hbound

/-- Step-count bound for Algorithm A: `T_heapOfA xs + tListOfA (heapOfA xs) ≤ 3 * xs.length *
    (Nat.clog 2 (xs.length + 1) + 1)`. -/
theorem t_sortA (xs : List α) :
    T_heapOfA xs + tListOfA (heapOfA xs) ≤
      3 * xs.length * (Nat.clog 2 (xs.length + 1) + 1) := by
  have h1 := T_heapOfA_log_bound xs
  have h2 := tListOfA_log_bound (heapOfA xs) (braun_heapOfA xs)
  rw [size_heapOfA] at h2
  -- `3 * L * (N + 1) = (L * (N + 1) + 2 * N * L) + 2 * L`: the
  -- two `A`-bounds leave `2 * L` of slack.
  have h3 : 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 1) =
      (xs.length * (Nat.clog 2 (xs.length + 1) + 1) + 2 * Nat.clog 2 (xs.length + 1) * xs.length) +
        2 * xs.length := by
    ring
  rw [h3]
  exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_add_right _ _)



/-! ### Phase 2, Algorithm B: `listOfB` and `heapOfB` -/

/-- Extract by repeated deletion, defined by fuel. It terminates on
    Braun trees, since `delMin` removes one element; the fuel `numNodes t` is
    the termination certificate, and `listOfB'_node` is the unfolding
    equation on Braun trees. -/
def listOfB : ℕ → BinaryTree α → List α
  | _, Leaf => []
  | 0, Node _ _ _ => []
  | (n + 1), Node l a r => a :: listOfB n (delMin (Node l a r))

/-- `listOfB'` of a tree, with fuel `numNodes t`. -/
def listOfB' (t : BinaryTree α) : List α := listOfB (numNodes t) t

/-- Unfolding equation for `listOfB'` on a Braun node:
    `listOfB' (Node l a r) = a :: listOfB' (delMin (Node l a r))`
    when `braun (Node l a r)`. -/
theorem listOfB'_node {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (hb : braun (Node l a r)) :
    listOfB' (Node l a r) = a :: listOfB' (delMin (Node l a r)) := by
  change listOfB (numNodes (Node l a r)) (Node l a r) =
    a :: listOfB (numNodes (delMin (Node l a r))) (delMin (Node l a r))
  have hsz : numNodes (delMin (Node l a r)) = numNodes (Node l a r) - 1 :=
    size_delMin hb
  have hfuel : numNodes (Node l a r) =
      numNodes (delMin (Node l a r)) + 1 := by
    have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
    omega
  rw [hfuel]
  simp only [listOfB]

/-- Extraction by repeated deletion preserves the multiset, when `braun t`, by strong induction
    on `numNodes t`. -/
theorem mset_listOfB : ∀ (t : BinaryTree α), braun t →
    ((listOfB' t : List α) : Multiset α) = msetTree t := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil => intro _; simp [listOfB', listOfB, msetTree]
      | node a l r =>
          intro hb
          rw [listOfB'_node hb]
          have hlt : numNodes (delMin (Node l a r)) < m := by
            have hsz := size_delMin (t := Node l a r) hb
            have : numNodes (Node l a r) = m := h
            have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
            omega
          have h1 := ih (numNodes (delMin (Node l a r))) hlt
            (delMin (Node l a r)) rfl (braun_delMin hb)
          have hdelm : msetTree (delMin (Node l a r)) =
              msetTree (Node l a r) - {a} :=
            mset_delMin hb l a r rfl
          have hcoe : ((a :: listOfB' (delMin (Node l a r)) : List α) : Multiset α) =
              {a} + ((listOfB' (delMin (Node l a r)) : List α) : Multiset α) := by simp
          have hle : ({a} : Multiset α) ≤ msetTree (Node l a r) :=
            Multiset.singleton_le.mpr (by simp [msetTree])
          rw [hcoe, h1, hdelm, add_tsub_cancel_of_le hle]

/-- Extraction by repeated deletion, at the level of element sets:
    `y ∈ listOfB' t ↔ y ∈ t` when `braun t`. -/
theorem set_listOfB : ∀ (t : BinaryTree α), braun t →
    ∀ (y : α), y ∈ listOfB' t ↔ y ∈ t := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil => intro _ y; simp [listOfB', listOfB]
      | node a l r =>
          intro hb y
          rw [listOfB'_node hb]
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hy)
            · simp
            · have hlt : numNodes (delMin (Node l a r)) < m := by
                have hsz := size_delMin (t := Node l a r) hb
                have : numNodes (Node l a r) = m := h
                have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
                omega
              have h1 := ih (numNodes (delMin (Node l a r))) hlt
                (delMin (Node l a r)) rfl (braun_delMin hb) y
              have hy' : y ∈ delMin (Node l a r) := h1.mp hy
              have hy_mset : y ∈ msetTree (delMin (Node l a r)) :=
                mem_msetTree.mp hy'
              have hy_le : y ∈ msetTree (Node l a r) := by
                have hdelm : msetTree (delMin (Node l a r)) =
                    msetTree (Node l a r) - {a} :=
                  mset_delMin hb l a r rfl
                rw [hdelm] at hy_mset
                exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hy_mset
              exact mem_msetTree.mpr hy_le
          · intro hy
            by_cases hya : y = a
            · exact Or.inl hya
            · right
              have hlt : numNodes (delMin (Node l a r)) < m := by
                have hsz := size_delMin (t := Node l a r) hb
                have : numNodes (Node l a r) = m := h
                have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
                omega
              have h1 := ih (numNodes (delMin (Node l a r))) hlt
                (delMin (Node l a r)) rfl (braun_delMin hb) y
              apply h1.mpr
              have hy_mset : y ∈ msetTree (Node l a r) :=
                mem_msetTree.mp hy
              have hdelm : msetTree (delMin (Node l a r)) =
                  msetTree (Node l a r) - {a} :=
                mset_delMin hb l a r rfl
              rw [mem_msetTree, hdelm]
              have hcount : (msetTree (Node l a r) - {a}).count y =
                  (msetTree (Node l a r)).count y := by
                rw [Multiset.count_sub, Multiset.count_singleton]
                simp [hya]
              rw [← Multiset.count_pos, hcount]
              exact Multiset.count_pos.mpr hy_mset

/-- Extraction by repeated deletion produces a sorted list:
    `List.Pairwise (· ≤ ·) (listOfB' t)` when `braun t` and `CartesianTree.HeapOrdered t`,
    by strong induction on `numNodes t`. -/
theorem sorted_listOfB : ∀ (t : BinaryTree α), braun t → CartesianTree.HeapOrdered t →
    List.Pairwise (· ≤ ·) (listOfB' t) := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil => intro _ _; simp [listOfB', listOfB]
      | node a l r =>
          intro hb ht
          rw [listOfB'_node hb]
          have htNode : CartesianTree.HeapOrdered (Node l a r) := ht
          have hlt : numNodes (delMin (Node l a r)) < m := by
            have hsz := size_delMin (t := Node l a r) hb
            have : numNodes (Node l a r) = m := h
            have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
            omega
          have h1 := ih (numNodes (delMin (Node l a r))) hlt
            (delMin (Node l a r)) rfl (braun_delMin hb) (heap_delMin ht hb)
          refine List.pairwise_cons.mpr ⟨?_, h1⟩
          intro b hb_mem
          have hb' : b ∈ delMin (Node l a r) := by
            have hs := set_listOfB (delMin (Node l a r)) (braun_delMin hb) b
            exact hs.mp hb_mem
          have hb_mset : b ∈ msetTree (delMin (Node l a r)) :=
            mem_msetTree.mp hb'
          have hb_le : b ∈ msetTree (Node l a r) := by
            have hdelm : msetTree (delMin (Node l a r)) =
                msetTree (Node l a r) - {a} :=
              mset_delMin hb l a r rfl
            rw [hdelm] at hb_mset
            exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hb_mset
          exact heap_root_le htNode b hb_le

/-- the `heapify` heap of a list. -/
def heapOfB (xs : List α) : BinaryTree α := (heapify xs.length xs).1

/-- The list produced by Algorithm B is sorted. -/
theorem sortedB (xs : List α) : List.Pairwise (· ≤ ·) (listOfB' (heapOfB xs)) :=
  sorted_listOfB (heapOfB xs) (braun_heapify (le_refl _)) (heap_heapify (le_refl _))

/-- Algorithm B preserves the multiset. -/
theorem msetB (xs : List α) :
    ((listOfB' (heapOfB xs) : List α) : Multiset α) = (xs : Multiset α) := by
  rw [mset_listOfB (heapOfB xs) (braun_heapify (le_refl _))]
  rw [heapOfB, mset_heapify (le_refl _)]
  simp

/-- Time of building a heap by `heapify`: `length xs + tHeapify (length xs) xs`. -/
def T_heapOfB (xs : List α) : ℕ := xs.length + tHeapify xs.length xs

/-- The `heapify` heap
    has `length xs` elements. -/
theorem size_heapOfB (xs : List α) : numNodes (heapOfB xs) = xs.length := by
  rw [heapOfB, size_eq_card_msetTree, mset_heapify (le_refl _), List.take_length]
  simp

/-! ### Phase 2, Algorithm B: running time -/

/-- Step count of deleting the leftmost element: 0 on `Leaf`, 1 on
    a node with a `Leaf` left child, otherwise 2 plus the step count
    of deleting from the left child (charged whether or not `delLeft`
    succeeds). -/
def tDelLeft : BinaryTree α → ℕ
  | nil => 0
  | node _ Leaf _ => 1
  | Node (Node l₁ x₁ r₁) _x _r =>
      match delLeft (Node l₁ x₁ r₁) with
      | some (_, _) => 2 + tDelLeft (Node l₁ x₁ r₁)
      | none => 2 + tDelLeft (Node l₁ x₁ r₁)

/-- Step count of deleting the minimum: 0 on `Leaf` and on a node
    with a `Leaf` left child; otherwise the `tDelLeft` cost plus the
    `tSiftDown` cost when `delLeft` succeeds (the `tDelLeft` cost
    alone when it returns `none`). -/
def tDelMin : BinaryTree α → ℕ
  | nil => 0
  | node _ Leaf _ => 0
  | Node (Node l₁ x₁ r₁) _ r =>
      match delLeft (Node l₁ x₁ r₁) with
      | some (y, l') => tDelLeft (Node l₁ x₁ r₁) + tSiftDown r y l'
      | none => tDelLeft (Node l₁ x₁ r₁)

/-- Step count of extraction by repeated deletion, defined by fuel
    (it terminates on Braun trees; the fuel `numNodes t` is the certificate). -/
def tListOfB : ℕ → BinaryTree α → ℕ
  | _, Leaf => 0
  | 0, Node _ _ _ => 0
  | (n + 1), Node l a r =>
      1 + tDelMin (Node l a r) + tListOfB n (delMin (Node l a r))

/-- `tListOfB'` of a tree, with fuel `numNodes t`. -/
def tListOfB' (t : BinaryTree α) : ℕ := tListOfB (numNodes t) t

/-- Unfolding equation for `tListOfB'` on a Braun node:
    `tListOfB' (Node l a r) = 1 + tDelMin (Node l a r) + tListOfB' (delMin (Node l a r))`
    when `braun (Node l a r)`. -/
theorem tListOfB'_node {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (hb : braun (Node l a r)) :
    tListOfB' (Node l a r) =
      1 + tDelMin (Node l a r) + tListOfB' (delMin (Node l a r)) := by
  change tListOfB (numNodes (Node l a r)) (Node l a r) =
    1 + tDelMin (Node l a r)
      + tListOfB (numNodes (delMin (Node l a r)))
        (delMin (Node l a r))
  have hsz : numNodes (delMin (Node l a r)) = numNodes (Node l a r) - 1 :=
    size_delMin hb
  have hfuel : numNodes (Node l a r) =
      numNodes (delMin (Node l a r)) + 1 := by
    have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
    omega
  rw [hfuel]
  simp only [tListOfB]

omit [LinearOrder α] in
/-- Step-count bound for `tDelLeft`: `tDelLeft t ≤ 2 * height t` for non-empty `t`, with no
    `braun` / `CartesianTree.HeapOrdered` hypothesis. -/
theorem tDelLeft_bound {t : BinaryTree α} (ht : t ≠ Leaf) :
    tDelLeft t ≤ 2 * height t := by
  induction t with
  | nil => exact absurd rfl ht
  | node c l r ih =>
      cases l with
      | nil =>
          simp only [tDelLeft, height]
          omega
      | node x₁ l₁ r₁ =>
          have h1 : tDelLeft (Node l₁ x₁ r₁) ≤ 2 * height (Node l₁ x₁ r₁) :=
            ih (by simp)
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Node l₁ x₁ r₁ : BinaryTree α) ≠ Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              have hT : tDelLeft (Node (Node l₁ x₁ r₁) c r) =
                  2 + tDelLeft (Node l₁ x₁ r₁) := by simp [tDelLeft, hdl]
              have hd : height (Node (Node l₁ x₁ r₁) c r) =
                  max (height (Node l₁ x₁ r₁)) (height r) + 1 := rfl
              rw [hT]
              simp only [Node] at h1 hd ⊢
              omega

/-- Step-count bound for `tDelMin`: `tDelMin t ≤ 3 * height t` when `braun t`. -/
theorem tDelMin_bound {t : BinaryTree α} (hb : braun t) :
    tDelMin t ≤ 3 * height t := by
  cases t with
  | nil => simp [tDelMin, height]
  | node c l r =>
      cases l with
      | nil => simp [tDelMin, height]
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Node l₁ x₁ r₁ : BinaryTree α) ≠ Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have hbl : braun (Node l₁ x₁ r₁) := by
                rw [braun_node] at hb
                exact hb.2.1
              have hbr : braun (Node r y l') := by
                exact braun_siftDown_arg hb hdl'
              have h1 : tDelLeft (Node l₁ x₁ r₁) ≤
                  2 * height (Node l₁ x₁ r₁) :=
                tDelLeft_bound (by simp)
              have h2 : tSiftDown r y l' ≤ height (Node r y l') :=
                tSiftDown_height hbr
              have h3 : height (Node r y l') ≤
                  height (Node (Node l₁ x₁ r₁) c r) := by
                have hh1 := delLeft_height hdl'
                simp only [height] at *
                omega
              have ha : height (Node l₁ x₁ r₁) ≤
                  height (Node (Node l₁ x₁ r₁) c r) := by
                simp only [height]
                omega
              have hT : tDelMin (Node (Node l₁ x₁ r₁) c r) =
                  tDelLeft (Node l₁ x₁ r₁) + tSiftDown r y l' := by
                simp [tDelMin, hdl]
              rw [hT]
              simp only [Node] at h1 h2 h3 ha hT ⊢
              omega

/-- Deleting the minimum does not increase the height: `height (delMin t) ≤ height t` when
    `braun t`. -/
theorem delMin_height {t : BinaryTree α} (hb : braun t) :
    height (delMin t) ≤ height t := by
  cases t with
  | nil => simp [delMin, height]
  | node c l r =>
      cases l with
      | nil => simp [delMin, height]
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Node l₁ x₁ r₁ : BinaryTree α) ≠ Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have hbr : braun (Node r y l') := braun_siftDown_arg hb hdl'
              have h1 : height (siftDown r y l') ≤ height (Node r y l') :=
                siftDown_height hbr
              have h2 : height (Node r y l') ≤
                  height (Node (Node l₁ x₁ r₁) c r) := by
                have hh1 := delLeft_height hdl'
                simp only [height] at *
                omega
              have hsd : delMin (Node (Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by
                simp [delMin, hdl]
              rw [hsd]
              simp only [Node] at h1 h2 ⊢
              omega

/-- Step-count bound for extraction by repeated deletion, proved by
    strong induction on `numNodes t`: if `braun t` and `height t ≤ n` then
    `tListOfB' t ≤ 3 * (n + 1) * numNodes t`. It is the bound itself, not an
    induction principle; `tListOfB_bound` instantiates it at
    `n = height t`. -/
theorem tListOfB_induct : ∀ (t : BinaryTree α) (n : ℕ),
    braun t → height t ≤ n → tListOfB' t ≤ 3 * (n + 1) * numNodes t := by
  intro t
  induction h : numNodes t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
      cases t with
      | nil => intro _ n _; simp [tListOfB', tListOfB, numNodes]
      | node a l r =>
          intro n hb hn
          rw [tListOfB'_node hb]
          have hlt : numNodes (delMin (Node l a r)) < m := by
            have hsz := size_delMin (t := Node l a r) hb
            have : numNodes (Node l a r) = m := h
            have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
            omega
          have hih := ih (numNodes (delMin (Node l a r))) hlt
            (delMin (Node l a r)) rfl n (braun_delMin hb) (le_trans (delMin_height hb) hn)
          have htm := tDelMin_bound hb
          have hsz : numNodes (Node l a r) = numNodes (delMin (Node l a r)) + 1 := by
            have h1 := size_delMin (t := Node l a r) hb
            have hpos : 0 < numNodes (Node l a r) := by simp [numNodes]
            omega
          have hexp : 3 * (n + 1) * m =
              3 * (n + 1) * numNodes (delMin (Node l a r)) + 3 * (n + 1) := by
            have : m = numNodes (delMin (Node l a r)) + 1 := by
              simp only [Node] at hsz ⊢
              omega
            rw [this]
            ring
          have hgoal : 1 + tDelMin (Node l a r)
              + tListOfB' (delMin (Node l a r)) ≤ 3 * (n + 1) * m := by
            change 1 + tDelMin (BinaryTree.node a l r)
                + tListOfB' (delMin (BinaryTree.node a l r)) ≤ 3 * (n + 1) * m
            have hn2 : height (BinaryTree.node a l r) ≤ n := hn
            have hexp2 : 3 * (n + 1) * m =
                3 * (n + 1) * numNodes (delMin (BinaryTree.node a l r)) + 3 * (n + 1) := hexp
            have hih2 : tListOfB' (delMin (BinaryTree.node a l r)) ≤
                3 * (n + 1) * numNodes (delMin (BinaryTree.node a l r)) := hih
            omega
          exact hgoal

/-- Step-count bound for extraction by repeated deletion: `tListOfB' t ≤ 3 * (height t + 1) *
    numNodes t` when `braun t`. -/
theorem tListOfB_bound (t : BinaryTree α) (hb : braun t) :
    tListOfB' t ≤ 3 * (height t + 1) * numNodes t :=
  tListOfB_induct t (height t) hb le_rfl

/-- `O(n log n)` step-count bound for whole extraction by repeated
    deletion on `braun` trees: `tListOfB' t ≤ 3 * (Nat.clog 2 (numNodes t + 1) + 1) * numNodes t`
    when `braun t`, via `height_acomplete`. The bound is linearithmic
    in `numNodes t`, not logarithmic: it charges at least one step per
    emitted element. -/
theorem tListOfB_log_bound (t : BinaryTree α) (hb : braun t) :
    tListOfB' t ≤ 3 * (Nat.clog 2 (numNodes t + 1) + 1) * numNodes t := by
  have hbound := tListOfB_bound t hb
  have hheight : height t = Nat.clog 2 (numNodes t + 1) := by
    have hac : acomplete t := braun_acomplete hb
    have h := height_acomplete hac
    exact h
  rw [hheight] at hbound
  exact hbound

/-- Step-count bound for building the `heapify` heap: `T_heapOfB xs ≤ 6 * xs.length + 1`. -/
theorem tHeapOfB_bound (xs : List α) :
    T_heapOfB xs ≤ 6 * xs.length + 1 := by
  change xs.length + tHeapify xs.length xs ≤ 6 * xs.length + 1
  have h := t_heapify_bound (le_refl xs.length)
  omega

/-- Step-count bound for Algorithm B: `T_heapOfB xs + tListOfB' (heapOfB xs) ≤ 3 * xs.length *
    (Nat.clog 2 (xs.length + 1) + 3) + 1`. -/
theorem t_sortB (xs : List α) :
    T_heapOfB xs + tListOfB' (heapOfB xs) ≤
      3 * xs.length * (Nat.clog 2 (xs.length + 1) + 3) + 1 := by
  have h1 : T_heapOfB xs ≤ 6 * xs.length + 1 := tHeapOfB_bound xs
  have h2 := tListOfB_log_bound (heapOfB xs) (braun_heapify (le_refl _))
  rw [size_heapOfB] at h2
  have h3 : 3 * xs.length * (Nat.clog 2 (xs.length + 1) + 3) + 1 =
      (6 * xs.length + 1) + 3 * (Nat.clog 2 (xs.length + 1) + 1) * xs.length := by
    ring
  rw [h3]
  exact Nat.add_le_add h1 h2

end Cslib.Algorithms.Lean.BraunTree.Sorting
