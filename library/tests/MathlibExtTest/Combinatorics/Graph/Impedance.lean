/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.Impedance
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Tests for `MathlibExt.Combinatorics.Graph.Impedance`

The fixtures are weighted graphs on `Fin 4` and `Fin 3` with rational weights, so every cut,
width, impedance and bisection value below is computed by the kernel (`decide +kernel`): the path
`0 - 1 - 2 - 3` and the star with centre `0` (unit weights), a weighted graph `wt`, and two
asymmetric weight functions `dir` and `skew` that separate the two directions of a cut. The tests
check the cut `cut` and the cut inside a bag `cutIn`, the width `width` (including the `0` it
starts from), the crusades `crusadeOf` and the predicate `IsCrusade` (positive and negative
cases), the orderings `orderings`, the impedance `impedance` and the cutwidth `cutwidth` (the
least width, not the largest), the minimum bisection `minBisection` (parts of `⌊|B| / 2⌋` nodes),
the split trees (`support`, `order`, `depth`, `IsDisjoint`, `AllSplits`), and instances of some
of the main theorems.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Graph.Impedance

open MathlibExt.Combinatorics.Graph.Impedance Finset

/-- The path `0 - 1 - 2 - 3` with unit weights. -/
def path4 : Fin 4 → Fin 4 → ℚ := ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]]

/-- The star with centre `0` and leaves `1`, `2`, `3`, with unit weights. -/
def star4 : Fin 4 → Fin 4 → ℚ := ![![0, 1, 1, 1], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]]

/-- A weighted graph on four nodes. -/
def wt : Fin 4 → Fin 4 → ℚ :=
  ![![0, 1 / 2, 1 / 4, 0], ![1 / 2, 0, 1, 0], ![1 / 4, 1, 0, 1 / 3], ![0, 0, 1 / 3, 0]]

/-- Asymmetric weights: `w 0 1 = 2`, `w 2 1 = 5`, all others `0`. -/
def dir : Fin 3 → Fin 3 → ℚ := ![![0, 2, 0], ![0, 0, 0], ![0, 5, 0]]

/-- Asymmetric weights `1` on every pair except `w 1 0 = w 2 0 = 0`. -/
def skew : Fin 3 → Fin 3 → ℚ := ![![0, 1, 1], ![0, 0, 1], ![0, 1, 0]]

/-! ### Cuts -/

example : cut path4 {0} = 1 := by decide +kernel
example : cut path4 {1} = 2 := by decide +kernel
example : cut path4 {0, 1} = 1 := by decide +kernel
example : cut path4 {1, 2} = 2 := by decide +kernel
example : cut path4 univ = 0 := by decide +kernel
example : cut path4 ∅ = 0 := cut_empty path4
-- the cut sums `w u v` from `u ∈ A` to `v ∉ A`, not the reverse direction
example : cut dir {0} = 2 := by decide +kernel
example : cut dir {1} = 0 := by decide +kernel
-- the cut inside a bag only counts the other nodes of the bag
example : cutIn path4 {1, 2} {1} = 1 := by decide +kernel
example : cutIn dir univ {0} = 2 := by decide +kernel
example : cutIn dir {0, 1} {1} = 0 := by decide +kernel
example : cutIn dir {0, 1} {0} = 2 := by decide +kernel
example : cutIn path4 univ {0, 1} = cut path4 {0, 1} := by decide +kernel

/-! ### Width and crusades -/

example : width path4 [] = 0 := rfl
example : width path4 [{1}, {0}] = 2 := by decide +kernel
example : width path4 [{0}, {1}] = 2 := by decide +kernel
example : width path4 [{0, 1}, {1, 2}, {1}] = 2 := by decide +kernel
-- the width starts from `0`, so negative cuts do not lower it
example : width (fun _ _ : Fin 4 => (-1 : ℚ)) [{0}] = 0 := by decide +kernel
example : crusadeOf ([0, 1, 2] : List (Fin 4)) = [{0, 1, 2}, {1, 2}, {2}, ∅] := by decide
example : crusadeOf ([] : List (Fin 4)) = [∅] := by decide
example : (crusadeOf ([2, 0, 1] : List (Fin 4))).length = 4 := by decide
example : IsCrusade ({0, 1, 2} : Finset (Fin 4)) ∅ [{0, 1, 2}, {0, 2}, {2}, ∅] := by
  unfold IsCrusade; decide
example : IsCrusade ({0, 1} : Finset (Fin 4)) {1} [{0, 1}, {1}] := by
  unfold IsCrusade; decide
example : IsCrusade (∅ : Finset (Fin 4)) ∅ [∅] := by
  unfold IsCrusade; decide
-- removing two nodes at once
example : ¬ IsCrusade ({0, 1, 2} : Finset (Fin 4)) ∅ [{0, 1, 2}, {2}, ∅] := by
  unfold IsCrusade; decide
-- a step that removes no node
example : ¬ IsCrusade ({0} : Finset (Fin 4)) ∅ [{0}, {0}, ∅] := by
  unfold IsCrusade; decide
-- a step that adds a node
example : ¬ IsCrusade ({0, 1} : Finset (Fin 4)) ∅ [{0, 1}, {1, 2}, {1}, ∅] := by
  unfold IsCrusade; decide
-- wrong start, wrong end, empty sequence
example : ¬ IsCrusade ({0, 1} : Finset (Fin 4)) ∅ [{0, 2}, {2}, ∅] := by
  unfold IsCrusade; decide
example : ¬ IsCrusade ({0, 1} : Finset (Fin 4)) ∅ [{0, 1}, {1}] := by
  unfold IsCrusade; decide
example : ¬ IsCrusade ({0} : Finset (Fin 4)) ∅ [] := by
  unfold IsCrusade; decide
example : ([1, 0] : List (Fin 4)) ∈ orderings {0, 1} := by decide +kernel
example : ([0, 0] : List (Fin 4)) ∉ orderings {0, 1} := by decide +kernel
example : ([0] : List (Fin 4)) ∉ orderings {0, 1} := by decide +kernel
example : (orderings ({0, 1, 2} : Finset (Fin 4))).card = 6 := by decide +kernel
example : orderings (∅ : Finset (Fin 4)) = {[]} := by decide +kernel

/-! ### Impedance and cutwidth -/

example : impedance path4 univ = 1 := by decide +kernel
example : cutwidth path4 = 1 := by decide +kernel
example : impedance path4 {1} = 2 := by decide +kernel
example : impedance path4 {1, 2} = 2 := by decide +kernel
example : impedance path4 {0, 3} = 2 := by decide +kernel
example : impedance path4 ∅ = 0 := impedance_empty path4
-- the least width: the worst ordering of the star has width `3`
example : cutwidth star4 = 2 := by decide +kernel
example : width star4 (crusadeOf [1, 2, 3, 0]) = 3 := by decide +kernel
example : impedance star4 {1, 2, 3} = 3 := by decide +kernel
example : impedance wt univ = 5 / 4 := by decide +kernel
example : impedance wt {0, 1, 2} = 5 / 4 := by decide +kernel
example : cut wt {0, 1, 2} = 1 / 3 := by decide +kernel
example : impedance dir univ = 0 := by decide +kernel

/-! ### Minimum bisection -/

example : minBisection path4 univ = 1 := by decide +kernel
example : minBisection path4 {0, 1, 2} = 1 := by decide +kernel
example : minBisection star4 univ = 2 := by decide +kernel
example : minBisection star4 {0, 1, 2} = 1 := by decide +kernel
example : minBisection wt univ = 13 / 12 := by decide +kernel
-- an odd bag uses parts of `⌊3 / 2⌋ = 1` node: the two-node part `{1, 2}` would cut `0`
example : minBisection skew univ = 1 := by decide +kernel
example : cutIn skew univ {1, 2} = 0 := by decide +kernel

/-! ### Split trees -/

open SplitTree

/-- The balanced split tree `((0, 1), (2, 3))`. -/
def T4 : SplitTree (Fin 4) := node (node (leaf 0) (leaf 1)) (node (leaf 2) (leaf 3))

/-- The caterpillar `(0, (1, (2, 3)))`. -/
def cat4 : SplitTree (Fin 4) := node (leaf 0) (node (leaf 1) (node (leaf 2) (leaf 3)))

example : T4.order = [0, 1, 2, 3] := by decide
example : cat4.order = [0, 1, 2, 3] := by decide
example : (node (leaf 3) (leaf 1) : SplitTree (Fin 4)).order = [3, 1] := by decide
example : T4.support = univ := by decide
example : (node (leaf 3) (leaf 1) : SplitTree (Fin 4)).support = {1, 3} := by decide
example : T4.depth = 2 := by decide
example : cat4.depth = 3 := by decide
example : (leaf 2 : SplitTree (Fin 4)).depth = 0 := by decide
example : (node (leaf 0) (node (leaf 1) (leaf 2)) : SplitTree (Fin 4)).depth = 2 := by decide
example : T4.IsDisjoint := by simp only [T4, IsDisjoint, support]; decide
example : ¬ (node (leaf 0) (leaf 0) : SplitTree (Fin 4)).IsDisjoint := by
  simp only [IsDisjoint, support]; decide
example : ¬ (node (leaf 0) (node (leaf 1) (leaf 0)) : SplitTree (Fin 4)).IsDisjoint := by
  simp only [IsDisjoint, support]; decide
-- disjointness is checked at every split, not only at the top
example : ¬ (node (node (leaf 0) (leaf 0)) (leaf 1) : SplitTree (Fin 4)).IsDisjoint := by
  simp only [IsDisjoint, support]; decide
example : ¬ (node (leaf 1) (node (leaf 0) (leaf 0)) : SplitTree (Fin 4)).IsDisjoint := by
  simp only [IsDisjoint, support]; decide
example : width path4 (crusadeOf T4.order) = 1 := by decide +kernel
example : width star4 (crusadeOf T4.order) = 3 := by decide +kernel

theorem T4_disjoint : T4.IsDisjoint := by simp only [T4, IsDisjoint, support]; decide

theorem T4_balanced :
    T4.AllSplits fun B L R => B.card ≤ 3 * L.card ∧ B.card ≤ 3 * R.card := by
  simp only [T4, AllSplits, support]; decide

-- the caterpillar's top split `{0} | {1, 2, 3}` is not `1/3`-balanced
example : ¬ cat4.AllSplits fun B L R => B.card ≤ 3 * L.card ∧ B.card ≤ 3 * R.card := by
  simp only [cat4, AllSplits, support]; decide

-- `AllSplits` checks the inner splits too
example : ¬ (node (node (leaf 0) (leaf 1)) (leaf 2) : SplitTree (Fin 4)).AllSplits
    fun B _ _ => B.card ≠ 2 := by
  simp only [AllSplits, support]; decide
example : ¬ (node (leaf 2) (node (leaf 0) (leaf 1)) : SplitTree (Fin 4)).AllSplits
    fun B _ _ => B.card ≠ 2 := by
  simp only [AllSplits, support]; decide
-- `AllSplits` sees each split with its bag, left part and right part
example : (node (leaf 0) (leaf 1) : SplitTree (Fin 4)).AllSplits fun B L R =>
    B = {0, 1} ∧ L = {0} ∧ R = {1} := by
  simp only [AllSplits, support]; decide

theorem path4_nonneg : ∀ u v, 0 ≤ path4 u v := by decide +kernel

theorem T4_cut : T4.AllSplits fun B _ R => cutIn path4 B R ≤ 1 * minBisection path4 B := by
  simp only [T4, AllSplits, support]; decide +kernel

/-! ### Instances of the theorems -/

example : impedance path4 T4.support ≤ width path4 (crusadeOf T4.order) ∧
    width path4 (crusadeOf T4.order) ≤ (1 + (T4.depth : ℚ) * 1) * impedance path4 T4.support :=
  impedance_le_width_order_le path4_nonneg zero_le_one T4_disjoint T4_cut

example : 3 ^ T4.depth ≤ 2 ^ T4.depth * T4.support.card :=
  three_pow_depth_le T4_disjoint T4_balanced

example : impedance path4 {1, 2} ≤ cutwidth path4 + cut path4 {1, 2} :=
  impedance_le_cutwidth_add_cut path4_nonneg _

example : minBisection path4 {1, 2} ≤ impedance path4 univ :=
  minBisection_le_impedance path4_nonneg (subset_univ _)

example : ∃ S ⊆ ({0, 1, 2} : Finset (Fin 4)), S.card = 2 ∧
    cutIn path4 {0, 1, 2} S ≤ impedance path4 univ :=
  exists_card_eq_cutIn_le_impedance path4_nonneg (subset_univ _) (by decide)

example : ∃ p, IsCrusade (univ : Finset (Fin 4)) ∅ p ∧ width star4 p = impedance star4 univ :=
  exists_isCrusade_width_eq_impedance star4 univ

example : IsCrusade (univ : Finset (Fin 4)) ∅ (crusadeOf T4.order) :=
  isCrusade_crusadeOf_order T4_disjoint

end MathlibExtTest.Combinatorics.Graph.Impedance
