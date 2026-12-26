/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.DynamicProgramming.KnuthYao.QuadrangleInequality
public import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Correctness
public import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.SearchCostRecursion
public meta import CSLibExt.Algorithms.Lean.DynamicProgramming.KnuthYao.QuadrangleInequality
public meta import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Basic
public meta import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Nat

/-!
# Tests for the quadrangle inequality and the interval recurrence

Signature checks, small proofs about the conditions on intervals (including what lies outside
the domain `[0, n]`), and executable checks of `intervalCost`, `largestOptimalRoot`,
`knuthWeight` and `weightedSearchCost`: against the optimal binary search tree table on the data
of CLRS Figure 14.10, and against a brute-force enumeration of all binary search trees on up to
six keys, with ties and negative weights.
-/

set_option autoImplicit false

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BinarySearchTree
open Cslib.Algorithms.Lean.KnuthYao

#check @QuadrangleInequality
#check @MonotoneOnIntervals
#check @monotoneOnIntervals_iff_subset
#check @intervalCost
#check @intervalCost_of_le
#check @intervalCost_self
#check @intervalCost_of_lt
#check @intervalCost_congr
#check @largestOptimalRoot
#check @largestOptimalRoot_mem
#check @largestOptimalRoot_minimizes
#check @intervalCost_eq_largestOptimalRoot
#check @le_largestOptimalRoot
#check @knuthWeight
#check @weightedSearchCost
#check @intervalCost_knuthWeight_minimal
#check @OptimalBST.expectedSearchCost_eq_of_recursion

namespace Cslib.Algorithms.Lean.KnuthYao.Tests

universe u

/-! ### The main statement at concrete types -/

example {R : Type u} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (n : ℕ) (p q : ℕ → R) :
    IsLeast {z : R | ∃ (tree : BinaryTree (Fin n)) (_ : inorder tree = List.finRange n),
      weightedSearchCost p q tree = z} (intervalCost (knuthWeight p q) 0 n) :=
  intervalCost_knuthWeight_minimal n p q

example (p q : ℕ → ℚ) :
    IsLeast {z : ℚ | ∃ (tree : BinaryTree (Fin 3)) (_ : inorder tree = List.finRange 3),
      weightedSearchCost p q tree = z} (intervalCost (knuthWeight p q) 0 3) :=
  intervalCost_knuthWeight_minimal 3 p q

example (p q : ℕ → ℕ) :
    IsLeast {z : ℕ | ∃ (tree : BinaryTree (Fin 2)) (_ : inorder tree = List.finRange 2),
      weightedSearchCost p q tree = z} (intervalCost (knuthWeight p q) 0 2) :=
  intervalCost_knuthWeight_minimal 2 p q

/-! ### The conditions on intervals -/

-- `j - i` satisfies the quadrangle inequality with equality and is monotone on intervals.
example (n : ℕ) : QuadrangleInequality n (fun i j : ℕ => (j : ℤ) - i) := by
  intro i i' j j' _ _ _ _
  dsimp only
  omega

example (n : ℕ) : MonotoneOnIntervals n (fun i j : ℕ => (j : ℤ) - i) := by
  intro i i' j j' _ _ _ _
  dsimp only
  omega

-- `i - j` is not monotone on intervals: `[1, 1] ⊆ [0, 1]` but `1 - 1 > 0 - 1`.
example : ¬ MonotoneOnIntervals 1 (fun i j : ℕ => (i : ℤ) - j) := by
  intro h
  have := h (i := 0) (i' := 1) (j := 1) (j' := 1) (by omega) (by omega) (by omega) (by omega)
  dsimp only at this
  omega

-- The same failure, through the inclusion form.
example : ¬ MonotoneOnIntervals 1 (fun i j : ℕ => (i : ℤ) - j) := by
  rw [monotoneOnIntervals_iff_subset]
  intro h
  have := h (i := 0) (i' := 1) (j := 1) (j' := 1) (by omega) (by omega)
    (Set.Icc_subset_Icc (by omega) le_rfl)
  omega

/-- A function that breaks the quadrangle inequality at `i = 0`, `i' = j = 1`, `j' = 2`. -/
private def bump (i j : ℕ) : ℤ := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

example : ¬ QuadrangleInequality 2 bump := by
  intro h
  have := h (i := 0) (i' := 1) (j := 1) (j' := 2) (by omega) (by omega) (by omega) (by omega)
  simp [bump] at this

-- The violation needs `j' = 2`, outside the intervals of `[0, 1]`.
example : QuadrangleInequality 1 bump := by
  intro i i' j j' _ _ _ _
  simp only [bump]
  split_ifs <;> omega

/-! ### Small values of the recurrence -/

example (w : ℕ → ℕ → ℚ) (i : ℕ) : intervalCost w i i = 0 := intervalCost_self w i

example (w : ℕ → ℕ → ℚ) : intervalCost w 3 1 = 0 := intervalCost_of_le w (by omega)

example (w : ℕ → ℕ → ℚ) (i : ℕ) : intervalCost w i (i + 1) = w i (i + 1) := by
  rw [intervalCost_of_lt w (by omega)]
  have hIoc : Finset.Ioc i (i + 1) = {i + 1} := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  simp [hIoc]

-- `c(0, 2)` does not see the weights of the intervals that end after `2`.
example (w : ℕ → ℕ → ℚ) :
    intervalCost w 0 2 = intervalCost (fun i j => if j ≤ 2 then w i j else 0) 0 2 :=
  intervalCost_congr fun _ _ _ _ h => by simp [h]

-- A tree on two keys: the key `2` at the root and the key `1` as its left child, so the empty
-- subtrees have depths `2, 2, 1` from the left.
private def twoKeyTree : BinaryTree (Fin 2) :=
  .node ⟨1, by decide⟩ (.node ⟨0, by decide⟩ .nil .nil) .nil

example : inorder twoKeyTree = List.finRange 2 := by decide

example : weightedSearchCost (fun k => if k = 1 then 1 else 10) (fun g => 100 * 10 ^ g)
    twoKeyTree = (12212 : ℕ) := by
  decide

/-! ### Executable checks -/

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

/-- All binary search trees whose inorder traversal is `a, a + 1, …, b - 1`. -/
private def searchTrees (n a b : ℕ) : List (BinaryTree (Fin n)) :=
  if a < b then
    ((List.finRange n).filter fun r => a ≤ r.val ∧ r.val < b).attach.flatMap fun r =>
      (searchTrees n a r.1.val).flatMap fun left =>
        (searchTrees n (r.1.val + 1) b).map fun right => .node r.1 left right
  else [.nil]
termination_by b - a
decreasing_by
  all_goals
    have hr := List.mem_filter.mp r.2
    simp only [decide_eq_true_eq] at hr
    omega

/-- The least element of a nonempty list of rationals. -/
private def listMin (values : List ℚ) : ℚ :=
  values.foldl min (values.headD 0)

/-- The largest `k` with `a < k ≤ b` minimizing `c(a, k - 1) + c(k, b)`, by a direct scan. -/
private def scanRoot (w : ℕ → ℕ → ℚ) (a b : ℕ) : ℕ :=
  let roots := (List.range' (a + 1) (b - a))
  let value := fun k => intervalCost w a (k - 1) + intervalCost w k b
  let best := listMin (roots.map value)
  (roots.filter fun k => value k == best).foldl max 0

/-- Checks the recurrence, its roots and the minimum weighted search cost on `n` keys. -/
private def verifyInstance (name : String) (n : ℕ) (p q : ℕ → ℚ) : IO Unit := do
  let w := knuthWeight p q
  -- The minimum weighted search cost over all binary search trees.
  let trees := searchTrees n 0 n
  require (trees.all fun tree => inorder tree == List.finRange n)
    s!"{name}: every enumerated tree is a binary search tree on the keys"
  let catalan := [1, 1, 2, 5, 14, 42, 132]
  require (trees.length == catalan.getD n 0) s!"{name}: number of binary search trees"
  let costs := trees.map (weightedSearchCost p q)
  require (listMin costs == intervalCost w 0 n) s!"{name}: c(0, n) is the minimum cost"
  -- The expected search cost of the optimal binary search tree module, which charges
  -- `depth + 1` for each gap, is the weighted search cost plus the total gap weight.
  let keys : Vector ℚ n := Vector.ofFn fun k => p (k.val + 1)
  let gaps : Vector ℚ (n + 1) := Vector.ofFn fun g => q g.val
  let gapWeight := ((List.range (n + 1)).map q).sum
  for tree in trees do
    if h : inorder tree = List.finRange n then
      require (OptimalBST.expectedSearchCost n keys gaps tree h ==
          weightedSearchCost p q tree + gapWeight)
        s!"{name}: expected search cost against the weighted search cost"
  -- The recurrence and its largest optimal roots on every interval.
  for b in List.range (n + 1) do
    for a in List.range b do
      if h : a < b then
        let root := largestOptimalRoot w a b h
        require (root == scanRoot w a b) s!"{name}: largest optimal root of ({a}, {b})"
        require (intervalCost w a b ==
            w a b + (intervalCost w a (root - 1) + intervalCost w root b))
          s!"{name}: the root attains the minimum at ({a}, {b})"

/-- CLRS Figure 14.10: key weights `p 1, …, p 5` and gap weights `q 0, …, q 5`. -/
private def figureP (k : ℕ) : ℚ := [0, 15/100, 10/100, 5/100, 10/100, 20/100].getD k 0
private def figureQ (g : ℕ) : ℚ := [5/100, 10/100, 5/100, 5/100, 5/100, 10/100].getD g 0

/-- The optimal binary search tree table holds `c(a, b) + ∑_{a ≤ g ≤ b} q g`. -/
private def verifyTable : IO Unit := do
  let p : Vector ℚ 5 := Vector.ofFn fun k => figureP (k.val + 1)
  let q : Vector ℚ 6 := Vector.ofFn fun g => figureQ g.val
  let table := (OptimalBST.optimalBST p q).ret.1
  for b in List.range 6 do
    for a in List.range (b + 1) do
      let gaps := ((List.range' a (b + 1 - a)).map figureQ).sum
      require (table[a]![b]! == intervalCost (knuthWeight figureP figureQ) a b + gaps)
        s!"table entry ({a}, {b})"
  require (intervalCost (knuthWeight figureP figureQ) 0 5 == 235/100) "c(0, 5) = 2.35"

private def verify : IO Unit := do
  verifyTable
  verifyInstance "Figure 14.10" 5 figureP figureQ
  for n in List.range 7 do
    verifyInstance s!"zero weights, n = {n}" n (fun _ => 0) (fun _ => 0)
    verifyInstance s!"signed weights, n = {n}" n
      (fun k => ((k * 7 % 5 : ℕ) : ℚ) - 2) (fun g => ((g * 3 % 4 : ℕ) : ℚ) / 3 - 1/2)
    verifyInstance s!"fractional weights, n = {n}" n
      (fun k => 1 / (k + 1 : ℚ)) (fun g => (g : ℚ) / 7)
  -- With all weights zero, every root is optimal, so the largest optimal root is `j`.
  for b in List.range 7 do
    for a in List.range b do
      if h : a < b then
        require (largestOptimalRoot (knuthWeight (fun _ => (0 : ℚ)) (fun _ => 0)) a b h == b)
          s!"ties choose the largest root at ({a}, {b})"
  IO.println "KNUTH_YAO_QUADRANGLE_OK"

#eval verify

end Cslib.Algorithms.Lean.KnuthYao.Tests
