/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Evaluating a NAND tree by reading the children in a random order

**Question.** A game tree whose leaves are won or lost, read from the side of the player to move,
is a tree of NAND gates: a position is won exactly when some move leads to a position lost for the
opponent. To evaluate it one reads leaves, and a node is settled as soon as one child is false.
Reading the children in a fixed order can be forced to read every leaf. How many leaves are read
on average when the order of the two children of every node is chosen by a fair coin?

**Setting.** A NAND tree is a binary tree with Boolean leaves; the value of an inner node is the
NAND of the values of its two children, true unless both are true. The algorithm reads the two
children of a node in an order given by a fair coin, independent at every inner node, and reads
the second child only when the first is true. Its cost is the number of leaves it reads. Let
$\lambda = (1 + \sqrt{33})/4 \approx 1.686$, the positive root of $\lambda^2 = \lambda/2 + 2$.

* `NandTree`, `value`, `height`, `leaves`: the trees, their values, heights and numbers of leaves.
* `Coins`, `run`, `expectedReads`: one coin per inner node, the run of the algorithm on a choice of
  coins, and the expected number of leaves read for fair independent coins.
* `run_ret`: every run returns the value of the tree.
* `expectedReads_leaf`, `expectedReads_node`: the expected number of leaves read is $1$ at a leaf
  and, at a node, half the sum over the two orders.
* `expectedReads_le_of_value_true`, `expectedReads_le_of_value_false`: for a tree of height at
  most $h$, at most $\lambda^h$ leaves are read on average if the tree is true, and at most
  $2\lambda^{h-1}$ if it is false and $h \ge 1$.
* `worst`, `le_expectedReads_worst_false`, `le_expectedReads_worst_true`: for every $h$ a complete
  tree of height $h$ on which this algorithm reads on average at least $\lambda^h$ leaves (false
  root) and at least $\lambda^{h+1}/2$ (true root).

**Reading.** With $N = 2^h$ leaves the upper bounds are of order $N^{\log_2 \lambda}$, with
$\log_2 \lambda \approx 0.754$, against $N$ for a fixed order on the worst tree; the lower bounds
show that the exponent cannot be improved for this algorithm. Nothing is said about other
algorithms.

## References

* M. Saks and A. Wigderson, *Probabilistic Boolean decision trees and the complexity of evaluating
  game trees*, 27th Annual Symposium on Foundations of Computer Science (1986).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.RandomizedNandTree

open Cslib.Algorithms.Lean
open scoped ENNReal

/-- **NAND trees.** A NAND tree is a finite binary tree whose leaves carry Boolean values and
whose inner nodes compute the NAND of the values of their two children. -/
inductive NandTree where
  /-- A leaf with a Boolean value. -/
  | leaf (b : Bool) : NandTree
  /-- An inner node with a left and a right child. -/
  | node (l r : NandTree) : NandTree
  deriving DecidableEq

namespace NandTree

/-- **The value of a NAND tree.** The value of a leaf is its Boolean value; the value of an inner
node is the NAND of the values of its two children: true unless both are true. -/
def value : NandTree → Bool
  | .leaf b => b
  | .node l r => !(value l && value r)

/-- **The height of a NAND tree.** A leaf has height $0$, and an inner node has height one more
than the larger height of its two children. -/
def height : NandTree → ℕ
  | .leaf _ => 0
  | .node l r => max (height l) (height r) + 1

/-- **The number of leaves of a NAND tree.** A leaf counts one, and an inner node the sum of the
numbers of leaves of its two children. -/
def leaves : NandTree → ℕ
  | .leaf _ => 1
  | .node l r => leaves l + leaves r

/-- **The coins of a NAND tree.** One Boolean coin for every inner node of the tree: nothing at a
leaf, and at an inner node the coin of the node with the coins of its two children. -/
def Coins : NandTree → Type
  | .leaf _ => Unit
  | .node l r => Bool × Coins l × Coins r

/-- **The coins of a NAND tree form a finite set.** There are $2^m$ choices of coins for a tree
with $m$ inner nodes. -/
instance instFintypeCoins : (t : NandTree) → Fintype (Coins t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r =>
    haveI := instFintypeCoins l
    haveI := instFintypeCoins r
    inferInstanceAs (Fintype (Bool × Coins l × Coins r))

/-- **A NAND tree has a choice of coins.** -/
instance instNonemptyCoins : (t : NandTree) → Nonempty (Coins t)
  | .leaf _ => inferInstanceAs (Nonempty Unit)
  | .node l r =>
    haveI := instNonemptyCoins l
    haveI := instNonemptyCoins r
    inferInstanceAs (Nonempty (Bool × Coins l × Coins r))

/-- **The run of the algorithm on a NAND tree for a choice of coins.** At a leaf it reads the
leaf, at a cost of one unit, and returns its value. At an inner node it reads first the left child
if the coin of the node is true and the right child otherwise; if the value of that child is
false it returns true without reading the other child, and otherwise it reads the other child and
returns the negation of its value. The cost is the number of leaves read. -/
def run : (t : NandTree) → Coins t → TimeM ℕ Bool
  | .leaf b, _ => do
      TimeM.tick 1
      pure b
  | .node l r, (c, cl, cr) =>
      if c then do
        let v ← run l cl
        if v then do
          let w ← run r cr
          pure !w
        else pure true
      else do
        let w ← run r cr
        if w then do
          let v ← run l cl
          pure !v
        else pure true

/-- **The expected number of leaves read on a NAND tree, for a fair independent coin at each inner
node.** The expected cost of the run when the coins are drawn uniformly from all choices of coins,
so that the coins of the inner nodes are fair and independent. -/
noncomputable def expectedReads (t : NandTree) : ℝ≥0∞ :=
  TimeM.expectedTime (run t) (PMF.uniformFintype (Coins t))

/-- **On every NAND tree and for every choice of coins, the algorithm returns the value of the
tree.**

Source: in substance, M. Saks and A. Wigderson, *Probabilistic Boolean decision trees and the
complexity of evaluating game trees*, 27th Annual Symposium on Foundations of Computer Science
(1986). -/
theorem run_ret : ∀ (t : NandTree) (c : Coins t), (run t c).ret = value t
  | .leaf b, _ => rfl
  | .node l r, (c, cl, cr) => by
      have hl := run_ret l cl
      have hr := run_ret r cr
      cases c <;> cases hvl : value l <;> cases hvr : value r <;>
        simp [run, value, hl, hr, hvl, hvr]

-- The number of leaves read at a node whose coin reads the left child first.
private theorem run_time_true (l r : NandTree) (cl : Coins l) (cr : Coins r) :
    (run (.node l r) (true, cl, cr)).time =
      (run l cl).time + if value l then (run r cr).time else 0 := by
  simp only [run, ↓reduceIte, TimeM.time_bind, run_ret]
  cases value l <;> simp

-- The number of leaves read at a node whose coin reads the right child first.
private theorem run_time_false (l r : NandTree) (cl : Coins l) (cr : Coins r) :
    (run (.node l r) (false, cl, cr)).time =
      (run r cr).time + if value r then (run l cl).time else 0 := by
  simp only [run, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, run_ret]
  cases value r <;> simp

-- The mean number of leaves read, as a real number.
private noncomputable def meanReads (t : NandTree) : ℝ :=
  (∑ c : Coins t, ((run t c).time : ℝ)) / Fintype.card (Coins t)

-- The expected number of leaves read is the mean.
private theorem expectedReads_eq (t : NandTree) :
    expectedReads t = ENNReal.ofReal (meanReads t) := by
  have hcard : (0 : ℝ) < Fintype.card (Coins t) := by exact_mod_cast Fintype.card_pos
  rw [expectedReads, TimeM.expectedTime, PMF.expectENN_uniformOfFintype, meanReads,
    ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _,
    ENNReal.div_eq_inv_mul, ENNReal.ofReal_natCast]
  simp only [ENNReal.ofReal_natCast]

-- The mean at a leaf.
private theorem meanReads_leaf (b : Bool) : meanReads (.leaf b) = 1 := by
  simp [meanReads, run]

-- The mean at a node, half the means of the two orders.
private theorem meanReads_node (l r : NandTree) :
    meanReads (.node l r) = (meanReads l + (if value l then meanReads r else 0) +
      (meanReads r + (if value r then meanReads l else 0))) / 2 := by
  have hl : (0 : ℝ) < Fintype.card (Coins l) := by exact_mod_cast Fintype.card_pos
  have hr : (0 : ℝ) < Fintype.card (Coins r) := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card (Coins (.node l r)) =
      2 * (Fintype.card (Coins l) * Fintype.card (Coins r)) := by
    change Fintype.card (Bool × Coins l × Coins r) = _
    simp [Fintype.card_prod]
  have hsum : ∑ c : Coins (.node l r), ((run (.node l r) c).time : ℝ) =
      ∑ cl : Coins l, ∑ cr : Coins r, ((run (.node l r) (true, cl, cr)).time : ℝ) +
        ∑ cl : Coins l, ∑ cr : Coins r, ((run (.node l r) (false, cl, cr)).time : ℝ) := by
    change ∑ c : Bool × Coins l × Coins r, _ = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
  rw [meanReads, hsum, hcard, meanReads, meanReads]
  simp only [run_time_true, run_time_false, Nat.cast_add, Nat.cast_ite, Nat.cast_zero,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  split_ifs <;> (try simp only [Finset.sum_const_zero, mul_zero, add_zero]) <;> field_simp

/-- **On a NAND tree made of a single leaf, the algorithm reads one leaf.**

Source: derived here. -/
theorem expectedReads_leaf (b : Bool) : expectedReads (.leaf b) = 1 := by
  rw [expectedReads_eq, meanReads_leaf, ENNReal.ofReal_one]

/-- **For a fair independent coin at each inner node, the expected number of leaves read at an
inner node is half the sum over the two orders.** Let $E(t)$ be the expected number of leaves read
on a NAND tree $t$ and $v(t)$ its value. For the node with children $l$ and $r$,
$$E = \tfrac12 \bigl(E(l) + [v(l)] E(r)\bigr) + \tfrac12 \bigl(E(r) + [v(r)] E(l)\bigr),$$
where $[v]$ is $1$ if $v$ is true and $0$ otherwise: in each order the first child is read, and the
second one only when the first is true.

Source: derived here. -/
theorem expectedReads_node (l r : NandTree) :
    expectedReads (.node l r) = (expectedReads l + (if value l then expectedReads r else 0) +
      (expectedReads r + (if value r then expectedReads l else 0))) / 2 := by
  have hl : 0 ≤ meanReads l := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  have hr : 0 ≤ meanReads r := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  rw [expectedReads_eq, expectedReads_eq, expectedReads_eq, meanReads_node,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  congr 1
  split_ifs <;> simp [ENNReal.ofReal_add, hl, hr, add_nonneg]

-- The number `(1 + √33)/4` is positive.
private theorem rate_pos : 0 < (1 + √33) / 4 := by positivity

-- The number `(1 + √33)/4` solves `x² = x/2 + 2`.
private theorem rate_sq : ((1 + √33) / 4) ^ 2 = (1 + √33) / 4 / 2 + 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)
  nlinarith [h]

-- The number `(1 + √33)/4` lies between `1` and `2`.
private theorem one_le_rate : 1 ≤ (1 + √33) / 4 ∧ (1 + √33) / 4 ≤ 2 := by
  have h3 : (3 : ℝ) ≤ √33 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h7 : √33 ≤ 7 := by
    rw [show (7 : ℝ) = √49 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  constructor <;> linarith

-- The mean is at most `x^h` for a true tree and `(2/x) x^h` for a false one, `x = (1 + √33)/4`.
private theorem meanReads_le : ∀ (t : NandTree) (h : ℕ), height t ≤ h →
    meanReads t ≤ if value t then ((1 + √33) / 4) ^ h else 2 / ((1 + √33) / 4) *
      ((1 + √33) / 4) ^ h
  | .leaf b, h, _ => by
      obtain ⟨h1, h2⟩ := one_le_rate
      have hp : 1 ≤ ((1 + √33) / 4) ^ h := one_le_pow₀ h1
      rw [meanReads_leaf]
      cases b
      · simp only [value, Bool.false_eq_true, ↓reduceIte]
        rw [div_mul_eq_mul_div, le_div_iff₀ rate_pos]
        nlinarith
      · simpa [value] using hp
  | .node l r, h, hh => by
      obtain ⟨h1, h2⟩ := one_le_rate
      have hx := rate_pos
      have hsq := rate_sq
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by simp only [height] at hh; omega⟩
      have hlk : height l ≤ k := by simp only [height] at hh; omega
      have hrk : height r ≤ k := by simp only [height] at hh; omega
      have il := meanReads_le l k hlk
      have ir := meanReads_le r k hrk
      set x := (1 + √33) / 4 with hxdef
      have hX : 0 < x ^ k := pow_pos hx k
      rw [meanReads_node, pow_succ]
      cases hvl : value l <;> cases hvr : value r <;>
        simp only [hvl, hvr, Bool.false_eq_true, ↓reduceIte, value, Bool.and_true,
          Bool.and_false, Bool.not_true, Bool.not_false, add_zero] at il ir ⊢
      · -- both children false: the node is true
        have : 2 / x * x ^ k ≤ x ^ k * x := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hx]
          nlinarith
        linarith
      · -- left false, right true
        have : 2 / x * x ^ k + x ^ k / 2 ≤ x ^ k * x := by
          rw [div_mul_eq_mul_div, div_add' _ _ _ hx.ne', div_le_iff₀ hx]
          nlinarith
        linarith
      · -- left true, right false
        have : 2 / x * x ^ k + x ^ k / 2 ≤ x ^ k * x := by
          rw [div_mul_eq_mul_div, div_add' _ _ _ hx.ne', div_le_iff₀ hx]
          nlinarith
        linarith
      · -- both children true: the node is false
        rw [mul_comm (x ^ k) x, ← mul_assoc, div_mul_cancel₀ _ hx.ne']
        linarith

/-- **For a fair independent coin at each inner node, at most $\lambda^h$ leaves are read on average
on a true NAND tree of height at most $h$, where $\lambda = (1 + \sqrt{33})/4$.** Let $t$ be a NAND
tree of value true and of height at most $h$. The expected number of leaves read by the algorithm
is at most $\lambda^h$.

Source: in substance, M. Saks and A. Wigderson, *Probabilistic Boolean decision trees and the
complexity of evaluating game trees*, 27th Annual Symposium on Foundations of Computer Science
(1986); the
constants are derived here. -/
theorem expectedReads_le_of_value_true {t : NandTree} (ht : value t = true) {h : ℕ}
    (hh : height t ≤ h) : expectedReads t ≤ ENNReal.ofReal (((1 + √33) / 4) ^ h) := by
  rw [expectedReads_eq]
  have := meanReads_le t h hh
  rw [ht] at this
  exact ENNReal.ofReal_le_ofReal this

/-- **For a fair independent coin at each inner node, at most $2\lambda^{h-1}$ leaves are read on
average on a false NAND tree of height at most $h \ge 1$, where $\lambda = (1 + \sqrt{33})/4$.** Let
$t$ be a NAND tree of value false and of height at most $h$, with $h \ge 1$. The expected number of
leaves read by the algorithm is at most $2\lambda^{h-1}$. For $h = 0$ the tree is a leaf and one
leaf is read.

Source: in substance, M. Saks and A. Wigderson, *Probabilistic Boolean decision trees and the
complexity of evaluating game trees*, 27th Annual Symposium on Foundations of Computer Science
(1986); the
constants are derived here. -/
theorem expectedReads_le_of_value_false {t : NandTree} (ht : value t = false) {h : ℕ}
    (hh : height t ≤ h) (h1 : 1 ≤ h) :
    expectedReads t ≤ ENNReal.ofReal (2 * ((1 + √33) / 4) ^ (h - 1)) := by
  rw [expectedReads_eq]
  have := meanReads_le t h hh
  rw [ht, ite_eq_right Bool.false_ne_true] at this
  refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp [rate_pos.ne']

/-- **The worst NAND trees of a given height.** For a Boolean $b$ and a height $h$, a complete NAND
tree of height $h$ with $2^h$ leaves and value $b$: a leaf of value $b$ for $h = 0$; for a false
tree, a node over two true trees of height $h - 1$; for a true tree, a node over a false tree and a
true tree of height $h - 1$. -/
def worst : Bool → ℕ → NandTree
  | true, 0 => .leaf true
  | false, 0 => .leaf false
  | true, h + 1 => .node (worst false h) (worst true h)
  | false, h + 1 => .node (worst true h) (worst true h)

/-- **The worst NAND tree for a Boolean $b$ has the value $b$.** -/
theorem value_worst : ∀ (b : Bool) (h : ℕ), value (worst b h) = b
  | true, 0 => rfl
  | false, 0 => rfl
  | true, h + 1 => by simp [worst, value, value_worst]
  | false, h + 1 => by simp [worst, value, value_worst]

/-- **The worst NAND tree of height $h$ has the height $h$.** -/
theorem height_worst : ∀ (b : Bool) (h : ℕ), height (worst b h) = h
  | true, 0 => rfl
  | false, 0 => rfl
  | true, h + 1 => by simp [worst, height, height_worst]
  | false, h + 1 => by simp [worst, height, height_worst]

/-- **The worst NAND tree of height $h$ has $2^h$ leaves,** so it is a complete binary tree. -/
theorem leaves_worst : ∀ (b : Bool) (h : ℕ), leaves (worst b h) = 2 ^ h
  | true, 0 => rfl
  | false, 0 => rfl
  | true, h + 1 => by simp [worst, leaves, leaves_worst, pow_succ]; ring
  | false, h + 1 => by simp [worst, leaves, leaves_worst, pow_succ]; ring

-- The means of the worst trees are at least `x^h` (false) and `x^(h+1)/2` (true).
private theorem le_meanReads_worst : ∀ h : ℕ,
    ((1 + √33) / 4) ^ h ≤ meanReads (worst false h) ∧
      ((1 + √33) / 4) ^ (h + 1) / 2 ≤ meanReads (worst true h)
  | 0 => by
      obtain ⟨_, h2⟩ := one_le_rate
      simp only [worst, meanReads_leaf, pow_zero, zero_add, pow_one]
      constructor <;> linarith
  | h + 1 => by
      obtain ⟨ihf, iht⟩ := le_meanReads_worst h
      have hsq := rate_sq
      have hx := rate_pos
      set x := (1 + √33) / 4 with hxdef
      have hX : 0 < x ^ h := pow_pos hx h
      simp only [worst, meanReads_node, value_worst, ↓reduceIte, Bool.false_eq_true, add_zero]
      constructor
      · linarith
      · have : x ^ (h + 1 + 1) / 2 = x ^ h + x ^ (h + 1) / 2 / 2 := by
          rw [pow_succ, pow_succ, mul_assoc, ← sq, hsq]
          ring
        linarith

/-- **For a fair independent coin at each inner node, this algorithm reads on average at least
$\lambda^h$ leaves on the worst false NAND tree of height $h$, where
$\lambda = (1 + \sqrt{33})/4$.** For every height $h$, on the complete false tree of height $h$ of
the worst trees, the expected number of leaves read by the algorithm of this module is at least
$\lambda^h$; with the upper bound, it lies between $\lambda^h$ and $2\lambda^{h-1}$. The statement
concerns this algorithm only; nothing is said about other algorithms.

Source: in substance, M. Saks and A. Wigderson, *Probabilistic Boolean decision trees and the
complexity of evaluating game trees*, 27th Annual Symposium on Foundations of Computer Science
(1986); the
constants are derived here. -/
theorem le_expectedReads_worst_false (h : ℕ) :
    ENNReal.ofReal (((1 + √33) / 4) ^ h) ≤ expectedReads (worst false h) := by
  rw [expectedReads_eq]
  exact ENNReal.ofReal_le_ofReal (le_meanReads_worst h).1

/-- **For a fair independent coin at each inner node, this algorithm reads on average at least
$\lambda^{h+1}/2$ leaves on the worst true NAND tree of height $h$, where
$\lambda = (1 + \sqrt{33})/4$.** For every height $h$, on the complete true tree of height $h$
of the worst trees, the expected number of leaves read by the algorithm of this module is at least
$\lambda^{h+1}/2$; with the upper bound, it lies between $\lambda^{h+1}/2$ and $\lambda^h$. The
statement concerns this algorithm only; nothing is said about other algorithms.

Source: in substance, M. Saks and A. Wigderson, *Probabilistic Boolean decision trees and the
complexity of evaluating game trees*, 27th Annual Symposium on Foundations of Computer Science
(1986); the
constants are derived here. -/
theorem le_expectedReads_worst_true (h : ℕ) :
    ENNReal.ofReal (((1 + √33) / 4) ^ (h + 1) / 2) ≤ expectedReads (worst true h) := by
  rw [expectedReads_eq]
  exact ENNReal.ofReal_le_ofReal (le_meanReads_worst h).2

end NandTree

end Cslib.Algorithms.Lean.RandomizedNandTree
