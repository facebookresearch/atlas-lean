/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random game trees: a sharp law at the root

In a deep game tree whose leaves are won at random, a small change of the probability of a won leaf
near a threshold decides who wins at the root. The leaves are independent, each won by the first
player MAX with probability $p$, and both players play perfectly on the realized tree.

**Setting.** The complete game tree with branching $b$ has $2d$ levels of moves, MAX moving at the
root, the second player MIN at the next level, and so on; its $b^{2d}$ leaves are labeled won or
lost for MAX. With the weight $p$ for a won leaf and $1 - p$ for a lost leaf, $P_d$ is the
probability that MAX wins at the root, and $f_b(x) = 1 - (1 - x^b)^b$.

* `Leaves`, `instFintypeLeaves`, `rootWin`, `labelWeight`, `winProb`, `levelMap`: the labelings of
  the leaves, the winner at the root, the weights, $P_d$ and $f_b$.
* `winProb_succ`: for every $b$ and every real $p$, $P_0 = p$ and $P_{d+1} = f_b(P_d)$ (for $p$
  outside $[0, 1]$ a polynomial identity).
* `exists_unique_threshold`: for $b \ge 2$, $y^b + y = 1$ has exactly one solution $\xi$ among all
  $y \ge 0$; $\xi \in (0, 1)$, the fixed points of $f_b$ in $[0, 1]$ are $0$, $\xi$ and $1$, and
  $f_b(x) - x$ has the sign of $x - \xi$ on $(0, 1)$.
* `tendsto_winProb`: for $b \ge 2$ and $0 \le p \le 1$, $P_d \to 1$ if $p > \xi$, $P_d \to 0$ if
  $p < \xi$, $P_d = \xi$ if $p = \xi$, and $1 - f_b(x) \le (b(1-x))^b$, $f_b(x) \le b x^b$ on
  $[0, 1]$.

**Reading.** For binary trees the threshold is $(\sqrt5 - 1)/2$: with leaves won with probability
$0.6$ the probability that MAX wins at the root tends to $0$ as the depth grows, with $0.63$ it
tends to $1$ (tests).

## References

* J. Pearl, *Asymptotic properties of minimax trees and game-searching procedures*, Artificial
  Intelligence 14 (1980).
* J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem Solving*,
  Addison-Wesley, 1984.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.GameTree.RandomLeafThreshold

open Finset Filter Topology

/-- **Labelings of the leaves of a complete game tree.** For a branching $b$ and a number $d$, the
labelings of the leaves of the complete game tree with $b$ moves in every inner position and $2d$
levels of moves: for $d = 0$ the tree is one leaf, labeled won (true) or lost (false) for the
first player MAX; for $d + 1$ a labeling assigns to every move $i$ of MAX at the root and every
reply $j$ of the second player MIN a labeling of the subtree with $2d$ levels reached after $i$ and
$j$.

Source: introduced here as notation. -/
def Leaves (b : ℕ) : ℕ → Type
  | 0 => Bool
  | d + 1 => Fin b → Fin b → Leaves b d

/-- **There are finitely many labelings.** For every branching $b$ and every $d$, the labelings of
the leaves of the complete game tree with $2d$ levels form a finite type.

Source: introduced here as notation. -/
instance instFintypeLeaves (b : ℕ) : (d : ℕ) → Fintype (Leaves b d)
  | 0 => inferInstanceAs (Fintype Bool)
  | d + 1 => by
    haveI := instFintypeLeaves b d
    exact inferInstanceAs (Fintype (Fin b → Fin b → Leaves b d))

/-- **Whether the first player wins at the root.** For a labeling $\ell$ of the leaves of the
complete game tree with branching $b$ and $2d$ levels, MAX to move at the root and MIN at the next
level: for $d = 0$ the label of the single leaf; for $d + 1$, MAX wins when MAX has a move $i$ such
that for every reply $j$ of MIN, MAX wins the subtree reached after $i$ and $j$. This is the value
when both players play perfectly on the labeled tree.

Source: the minimax value of the uniform game tree of J. Pearl, *Asymptotic properties of minimax
trees and game-searching procedures*, Artificial Intelligence 14 (1980); written here as a recursion
on the number of pairs of levels. -/
def rootWin (b : ℕ) : (d : ℕ) → Leaves b d → Bool
  | 0 => fun ℓ => (ℓ : Bool)
  | d + 1 => fun ℓ => decide (∃ i : Fin b, ∀ j : Fin b, rootWin b d (ℓ i j) = true)

/-- **The weight of a labeling.** For a real number $p$, the product over the leaves of $p$ for a
leaf won by MAX and $1 - p$ for a lost leaf. For $0 \le p \le 1$ it is the probability of the
labeling when the leaves are independent and each is won by MAX with probability $p$.

Source: introduced here as notation. -/
noncomputable def labelWeight (b : ℕ) (p : ℝ) : (d : ℕ) → Leaves b d → ℝ
  | 0 => fun ℓ => cond (ℓ : Bool) p (1 - p)
  | d + 1 => fun ℓ => ∏ i, ∏ j, labelWeight b p d (ℓ i j)

/-- **The probability that the first player wins at the root.** For a branching $b$, a real number
$p$ and a number $d$, the sum over the labelings of the leaves of the tree with $2d$ levels of their
weight times $1$ when MAX wins at the root and $0$ otherwise. For $0 \le p \le 1$ it is the
probability that MAX wins at the root when the leaves are independent and each is won by MAX with
probability $p$.

Source: the probability of a win at the root of a uniform game tree with independent leaves, studied
in J. Pearl, *Asymptotic properties of minimax trees and game-searching procedures*, Artificial
Intelligence 14 (1980); written here as a sum over the labelings. -/
noncomputable def winProb (b : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  ∑ ℓ : Leaves b d, labelWeight b p d ℓ * (if rootWin b d ℓ then 1 else 0)

/-- **The map of two levels.** For a branching $b$ and a real number $x$, the number $f_b(x) = 1 -
(1 - x^b)^b$. For $0 \le x \le 1$ it is the probability that MAX wins at a position with $b$ moves,
each leading to a position of MIN with $b$ replies, when the $b^2$ positions after them are
independent wins for MAX with probability $x$.

Source: the recursion map of J. Pearl, *Asymptotic properties of minimax trees and game-searching
procedures*, Artificial Intelligence 14 (1980); written here for the pairs of levels. -/
noncomputable def levelMap (b : ℕ) (x : ℝ) : ℝ := 1 - (1 - x ^ b) ^ b

-- Sums over the labelings of a tree with `2 (d + 1)` levels.
private theorem sum_leaves_succ {b d : ℕ} (F : Leaves b (d + 1) → ℝ) :
    ∑ ℓ : Leaves b (d + 1), F ℓ = ∑ ℓ : Fin b → Fin b → Leaves b d, F ℓ := rfl

-- The indicator of `∃ i, ∀ j, Q i j` as a product.
private theorem indicator_exists_forall {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : ι → κ → Prop)
    [∀ i j, Decidable (Q i j)] [Decidable (∃ i, ∀ j, Q i j)] :
    (if ∃ i, ∀ j, Q i j then (1 : ℝ) else 0) = 1 - ∏ i, (1 - ∏ j, if Q i j then 1 else 0) := by
  by_cases h : ∃ i, ∀ j, Q i j
  · obtain ⟨i₀, hi₀⟩ := h
    rw [ite_eq_left ⟨i₀, hi₀⟩, prod_eq_zero (mem_univ i₀)]
    · ring
    · rw [prod_eq_one fun j _ => ite_eq_left (hi₀ j)]
      ring
  · rw [ite_eq_right h, prod_eq_one fun i _ => ?_]
    · ring
    · obtain ⟨j, hj⟩ := not_forall.1 fun hi => h ⟨i, hi⟩
      rw [prod_eq_zero (mem_univ j) (ite_eq_right hj)]
      ring

/-- **For every branching $b$ and every real $p$ the weights of the labelings add up to $1$, the
probability that the first player wins at the root of a single leaf is $p$, and it satisfies
$P_{d+1} = 1 - (1 - P_d^b)^b$; for $0 \le p \le 1$ this is the probability for independent leaves,
each won with probability $p$, and for other $p$ a polynomial identity.** Let $b$ be a natural
number and $p$ a real number. Give each labeling of the leaves of the complete game tree with
branching $b$ and $2d$ levels the product of $p$ over the leaves won by MAX and $1 - p$ over the
lost leaves, and let $P_d$ be the total weight of the labelings with which MAX, moving first, wins
at the root when both players play perfectly. Then:

1. the weights of the labelings add up to $1$;
2. $P_0 = p$;
3. $P_{d+1} = 1 - (1 - P_d^b)^b$.

Source: in substance, the recursion is in J. Pearl, *Asymptotic properties of minimax trees and
game-searching procedures*, Artificial Intelligence 14 (1980) and J. Pearl, *Heuristics: Intelligent
Search Strategies for Computer Problem Solving*, Addison-Wesley, 1984. -/
theorem winProb_succ (b : ℕ) (p : ℝ) (d : ℕ) :
    ∑ ℓ : Leaves b d, labelWeight b p d ℓ = 1 ∧ winProb b p 0 = p ∧
      winProb b p (d + 1) = levelMap b (winProb b p d) := by
  have htot : ∀ d, ∑ ℓ : Leaves b d, labelWeight b p d ℓ = 1 := by
    intro d
    induction d with
    | zero =>
      change ∑ ℓ : Bool, cond ℓ p (1 - p) = 1
      rw [Fintype.sum_bool]
      simp
    | succ d ih =>
      rw [sum_leaves_succ]
      simp only [labelWeight]
      rw [← Fintype.prod_sum (fun _ : Fin b => fun m : Fin b → Leaves b d =>
        ∏ j, labelWeight b p d (m j))]
      simp only [← Fintype.prod_sum (fun _ : Fin b => fun ℓ : Leaves b d => labelWeight b p d ℓ),
        ih, prod_const_one]
  refine ⟨htot d, ?_, ?_⟩
  · change ∑ ℓ : Bool, cond ℓ p (1 - p) * (if ℓ = true then 1 else 0) = p
    rw [Fintype.sum_bool]
    simp
  · rw [winProb, sum_leaves_succ]
    simp only [labelWeight, rootWin, decide_eq_true_eq, indicator_exists_forall]
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [← Fintype.prod_sum (fun _ : Fin b => fun m : Fin b → Leaves b d =>
        ∏ j, labelWeight b p d (m j))]
    simp only [← Fintype.prod_sum (fun _ : Fin b => fun ℓ : Leaves b d => labelWeight b p d ℓ),
      htot d, prod_const_one]
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun _ : Fin b => fun m : Fin b → Leaves b d =>
        (∏ j, labelWeight b p d (m j)) * (1 - ∏ j, if rootWin b d (m j) = true then 1 else 0))]
    have hm : ∀ i : Fin b, ∑ m : Fin b → Leaves b d, (∏ j, labelWeight b p d (m j)) *
        (1 - ∏ j, if rootWin b d (m j) = true then (1 : ℝ) else 0) = 1 - winProb b p d ^ b := by
      intro i
      simp only [mul_sub, mul_one, sum_sub_distrib, ← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun _ : Fin b => fun ℓ : Leaves b d => labelWeight b p d ℓ),
        ← Fintype.prod_sum (fun _ : Fin b => fun ℓ : Leaves b d =>
          labelWeight b p d ℓ * (if rootWin b d ℓ = true then (1 : ℝ) else 0)), htot d,
        prod_const_one, prod_const, card_univ, Fintype.card_fin]
      rfl
    rw [prod_congr rfl fun i _ => hm i, prod_const, card_univ, Fintype.card_fin, levelMap]

/-! ### The map of two levels -/

-- The sum `S(x) = ∑_{i < b} (1 - x ^ b) ^ i x ^ (b - 1 - i)` of the factorization.
private noncomputable def geomS (b : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range b, (1 - x ^ b) ^ i * x ^ (b - 1 - i)

-- The factorization `f(x) - x = (1 - x - x ^ b) (1 - S(x))`.
private theorem levelMap_sub (b : ℕ) (x : ℝ) :
    levelMap b x - x = (1 - x - x ^ b) * (1 - geomS b x) := by
  have h := geom_sum₂_mul (1 - x ^ b) x b
  rw [levelMap, geomS]
  linear_combination h

-- `S(x) > 1` on `(0, 1)` for `b ≥ 2`.
private theorem one_lt_geomS {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 < geomS b x := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  set a := 1 - x ^ (m + 1) with ha
  have hxb : x ^ (m + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have ha0 : 0 < a := by rw [ha]; linarith
  have hgeom := mul_neg_geom_sum a m
  have h1a : 1 - a = x ^ (m + 1) := by rw [ha]; ring
  rw [h1a] at hgeom
  -- `S - 1 = ∑_{i < m} a ^ i (x ^ (m - i) - x ^ (m + 1))`
  have hS : geomS (m + 1) x - 1 = ∑ i ∈ range m, a ^ i * (x ^ (m - i) - x ^ (m + 1)) := by
    rw [geomS, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have e : ∑ i ∈ range m, a ^ i * (x ^ (m - i) - x ^ (m + 1)) =
        ∑ i ∈ range m, a ^ i * x ^ (m - i) - x ^ (m + 1) * ∑ i ∈ range m, a ^ i := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, hgeom]
    simp only [← ha]
    ring
  have hpos : 0 < ∑ i ∈ range m, a ^ i * (x ^ (m - i) - x ^ (m + 1)) := by
    refine sum_pos (fun i hi => mul_pos (pow_pos ha0 i) ?_) ⟨0, mem_range.2 (by omega)⟩
    have := mem_range.1 hi
    exact sub_pos.2 (pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by omega))
  linarith

-- The map `y ↦ y ^ b + y` is strictly increasing on `[0, ∞)`.
private theorem pow_add_lt {b : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hyz : y < z) :
    y ^ b + y < z ^ b + z :=
  add_lt_add_of_le_of_lt (pow_le_pow_left₀ hy hyz.le b) hyz

-- The map sends `[0, 1]` into itself and is monotone there.
private theorem levelMap_mem {b : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ levelMap b x ∧ levelMap b x ≤ 1 := by
  have h1 : x ^ b ≤ 1 := pow_le_one₀ hx0 hx1
  have h2 : 0 ≤ 1 - x ^ b := by linarith
  have h3 : (1 - x ^ b) ^ b ≤ 1 := pow_le_one₀ h2 (by linarith [pow_nonneg hx0 b])
  exact ⟨by rw [levelMap]; linarith, by rw [levelMap]; linarith [pow_nonneg h2 b]⟩

private theorem levelMap_mono {b : ℕ} {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    levelMap b x ≤ levelMap b y := by
  have h1 : x ^ b ≤ y ^ b := pow_le_pow_left₀ hx0 hxy b
  have h2 : 0 ≤ 1 - y ^ b := by linarith [pow_le_one₀ (hx0.trans hxy) hy1 (n := b)]
  have h3 : (1 - y ^ b) ^ b ≤ (1 - x ^ b) ^ b := pow_le_pow_left₀ h2 (by linarith) b
  rw [levelMap, levelMap]
  linarith

private theorem continuous_levelMap (b : ℕ) : Continuous (levelMap b) := by
  unfold levelMap
  fun_prop

/-- **For a branching $b \ge 2$ the equation $y^b + y = 1$ has exactly one solution $\xi$ among all
$y \ge 0$; it lies in $(0, 1)$, the fixed points of $f_b(x) = 1 - (1 - x^b)^b$ in $[0, 1]$ are $0$,
$\xi$ and $1$, $f_b(x) < x$ for $0 < x < \xi$ and $f_b(x) > x$ for $\xi < x < 1$.** Let $b \ge 2$.
Then there is a real number $\xi$ with:

1. $0 < \xi < 1$ and $\xi^b + \xi = 1$;
2. every $y \ge 0$ with $y^b + y = 1$ is $\xi$;
3. for $0 \le x \le 1$: $f_b(x) = x$ exactly when $x = 0$, $x = \xi$ or $x = 1$; $f_b(x) < x$ when
   $0 < x < \xi$; and $f_b(x) > x$ when $\xi < x < 1$.

Source: in substance, the threshold $\xi_b$ with $\xi_b^b + \xi_b = 1$ and its role are in J. Pearl,
*Asymptotic properties of minimax trees and game-searching procedures*, Artificial Intelligence 14
(1980) and J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem Solving*,
Addison-Wesley, 1984. Derived here: the proof through the factorization
$f_b(x) - x = (1 - x - x^b)(1 - S(x))$, with $S(x) = \sum_{i < b} (1 - x^b)^i x^{b-1-i} > 1$ on
$(0, 1)$. -/
theorem exists_unique_threshold {b : ℕ} (hb : 2 ≤ b) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ξ ^ b + ξ = 1 ∧ (∀ y : ℝ, 0 ≤ y → y ^ b + y = 1 → y = ξ) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (levelMap b x = x ↔ x = 0 ∨ x = ξ ∨ x = 1) ∧
        (0 < x → x < ξ → levelMap b x < x) ∧ (ξ < x → x < 1 → x < levelMap b x) := by
  have hb1 : b ≠ 0 := by omega
  -- the root of `y ^ b + y = 1`
  have hcont : ContinuousOn (fun y : ℝ => y ^ b + y) (Set.Icc 0 1) := by fun_prop
  obtain ⟨ξ, ⟨hξ0, hξ1⟩, hξ⟩ := intermediate_value_Icc zero_le_one hcont
    (show (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ b + 0) ((1 : ℝ) ^ b + 1) by
      simp only [zero_pow hb1, one_pow, add_zero, Set.mem_Icc]; norm_num)
  simp only at hξ
  have hξ0' : 0 < ξ := by
    rcases hξ0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hb1, add_zero] at hξ; norm_num at hξ
  have hξ1' : ξ < 1 := by
    rcases hξ1.lt_or_eq with h | h
    · exact h
    · rw [h, one_pow] at hξ; norm_num at hξ
  have huniq : ∀ y : ℝ, 0 ≤ y → y ^ b + y = 1 → y = ξ := by
    intro y hy hy1
    rcases lt_trichotomy y ξ with h | h | h
    · have := pow_add_lt (b := b) hy h; linarith
    · exact h
    · have := pow_add_lt (b := b) hξ0 h; linarith
  refine ⟨ξ, hξ0', hξ1', hξ, huniq, fun x hx => ?_⟩
  obtain ⟨hx0, hx1⟩ := hx
  -- the sign of `f(x) - x` on `(0, 1)`
  have hsign : 0 < x → x < 1 → (levelMap b x - x) * (1 - x - x ^ b) < 0 ∨ 1 - x - x ^ b = 0 := by
    intro h0 h1
    rw [levelMap_sub]
    have hS := one_lt_geomS hb h0 h1
    rcases lt_trichotomy (1 - x - x ^ b) 0 with h | h | h
    · left; nlinarith [mul_pos (neg_pos.2 h) (neg_pos.2 h)]
    · right; exact h
    · left; nlinarith [mul_pos h h]
  have h0map : levelMap b 0 = 0 := by simp [levelMap, zero_pow hb1]
  have h1map : levelMap b 1 = 1 := by simp [levelMap, zero_pow hb1]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h0 h1 => ?_, fun h0 h1 => ?_⟩
  · rcases hx0.lt_or_eq with h0 | h0
    · rcases hx1.lt_or_eq with h1 | h1
      · right; left
        rcases hsign h0 h1 with hs | hs
        · rw [h, sub_self, zero_mul] at hs; exact absurd hs (lt_irrefl 0)
        · exact huniq x hx0 (by linarith)
      · right; right; exact h1
    · left; exact h0.symm
  · rcases h with rfl | rfl | rfl
    · exact h0map
    · have e := levelMap_sub b x
      rw [show 1 - x - x ^ b = 0 by linarith, zero_mul] at e
      linarith
    · exact h1map
  · have hlt : x ^ b + x < ξ ^ b + ξ := pow_add_lt hx0 h1
    have hpos : 0 < 1 - x - x ^ b := by linarith
    rcases hsign h0 (h1.trans hξ1') with hs | hs
    · nlinarith
    · linarith
  · have hlt : ξ ^ b + ξ < x ^ b + x := pow_add_lt hξ0 h0
    have hneg : 1 - x - x ^ b < 0 := by linarith
    rcases hsign (hξ0'.trans h0) h1 with hs | hs
    · nlinarith
    · linarith

/-- **For a branching $b \ge 2$ and leaves that are independent wins for the first player with
probability $p \in [0, 1]$, the probability that the first player wins at the root of the complete
game tree with $2d$ levels tends to $1$ as $d \to \infty$ when $p > \xi$, tends to $0$ when
$p < \xi$, and equals $\xi$ for every $d$ when $p = \xi$, where $\xi \in (0, 1)$ solves
$\xi^b + \xi = 1$; moreover $1 - f_b(x) \le (b(1 - x))^b$ and $f_b(x) \le b x^b$ for
$x \in [0, 1]$.** Let $b \ge 2$, let $\xi \in (0, 1)$ with $\xi^b + \xi = 1$, and let
$0 \le p \le 1$. Let the leaves of the complete game tree with branching $b$ and $2d$ levels be
independent, each won by MAX with probability $p$, and let $P_d$ be the probability that MAX, moving
first, wins at the root when both players play perfectly. Let $f_b(x) = 1 - (1 - x^b)^b$. Then:

1. if $p > \xi$, then $P_d \to 1$;
2. if $p < \xi$, then $P_d \to 0$;
3. if $p = \xi$, then $P_d = \xi$ for every $d$;
4. for $0 \le x \le 1$, $1 - f_b(x) \le (b(1 - x))^b$ and $f_b(x) \le b x^b$.

Source: in substance, items 1 to 3 are in J. Pearl, *Asymptotic properties of minimax trees and
game-searching procedures*, Artificial Intelligence 14 (1980) and J. Pearl, *Heuristics: Intelligent
Search Strategies for Computer Problem Solving*, Addison-Wesley, 1984. Derived here: item 4, from
Bernoulli's inequality, applied twice. -/
theorem tendsto_winProb {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hξ : ξ ^ b + ξ = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ξ < p → Tendsto (fun d => winProb b p d) atTop (𝓝 1)) ∧
    (p < ξ → Tendsto (fun d => winProb b p d) atTop (𝓝 0)) ∧
    (p = ξ → ∀ d, winProb b p d = ξ) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - levelMap b x ≤ (b * (1 - x)) ^ b ∧ levelMap b x ≤ b * x ^ b := by
  obtain ⟨ξ', hξ0', hξ1', hξ', huniq, hmap⟩ := exists_unique_threshold hb
  have hξeq : ξ = ξ' := huniq ξ hξ0.le hξ
  subst hξeq
  have hrec : ∀ d, winProb b p (d + 1) = levelMap b (winProb b p d) :=
    fun d => (winProb_succ b p d).2.2
  have hP0 : winProb b p 0 = p := (winProb_succ b p 0).2.1
  have hcont := continuous_levelMap b
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp d => ?_, fun x hx => ?_⟩
  · -- above the threshold: an increasing sequence with limit `1`
    have hinv : ∀ d, ξ < winProb b p d ∧ winProb b p d ≤ 1 := by
      intro d
      induction d with
      | zero => rw [hP0]; exact ⟨hp, hp1⟩
      | succ d ih =>
        rw [hrec]
        have hx := ih
        have hm := levelMap_mem (b := b) (hξ0.le.trans hx.1.le) hx.2
        rcases hx.2.lt_or_eq with h1 | h1
        · exact ⟨hx.1.trans ((hmap _ ⟨(hξ0.trans hx.1).le, hx.2⟩).2.2 hx.1 h1), hm.2⟩
        · rw [h1, ((hmap 1 ⟨zero_le_one, le_rfl⟩).1).2 (Or.inr (Or.inr rfl))]
          exact ⟨hξ1, le_rfl⟩
    have hmono : Monotone fun d => winProb b p d := by
      refine monotone_nat_of_le_succ fun d => ?_
      rw [hrec]
      obtain ⟨h1, h2⟩ := hinv d
      rcases h2.lt_or_eq with h2 | h2
      · exact ((hmap _ ⟨(hξ0.trans h1).le, h2.le⟩).2.2 h1 h2).le
      · rw [h2, ((hmap 1 ⟨zero_le_one, le_rfl⟩).1).2 (Or.inr (Or.inr rfl))]
    have hbdd : BddAbove (Set.range fun d => winProb b p d) :=
      ⟨1, by rintro _ ⟨d, rfl⟩; exact (hinv d).2⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ d, winProb b p d with hL
    have hL1 : L ≤ 1 := ciSup_le fun d => (hinv d).2
    have hLξ : ξ < L := (hinv 0).1.trans_le (le_ciSup hbdd 0)
    have hfix : levelMap b L = L := by
      have h1 : Tendsto (fun d => winProb b p (d + 1)) atTop (𝓝 L) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun d => winProb b p (d + 1)) atTop (𝓝 (levelMap b L)) := by
        simp only [hrec]
        exact (hcont.tendsto L).comp hlim
      exact tendsto_nhds_unique h2 h1
    rcases ((hmap L ⟨(hξ0.trans hLξ).le, hL1⟩).1).1 hfix with h | h | h
    · linarith
    · linarith
    · rwa [h] at hlim
  · -- below the threshold: a decreasing sequence with limit `0`
    have hinv : ∀ d, 0 ≤ winProb b p d ∧ winProb b p d < ξ := by
      intro d
      induction d with
      | zero => rw [hP0]; exact ⟨hp0, hp⟩
      | succ d ih =>
        rw [hrec]
        have hm := levelMap_mem (b := b) ih.1 (ih.2.trans hξ1).le
        rcases ih.1.lt_or_eq with h0 | h0
        · exact ⟨hm.1, ((hmap _ ⟨ih.1, (ih.2.trans hξ1).le⟩).2.1 h0 ih.2).trans ih.2⟩
        · rw [← h0, ((hmap 0 ⟨le_rfl, zero_le_one⟩).1).2 (Or.inl rfl)]
          exact ⟨le_rfl, hξ0⟩
    have hanti : Antitone fun d => winProb b p d := by
      refine antitone_nat_of_succ_le fun d => ?_
      rw [hrec]
      obtain ⟨h1, h2⟩ := hinv d
      rcases h1.lt_or_eq with h1 | h1
      · exact ((hmap _ ⟨h1.le, (h2.trans hξ1).le⟩).2.1 h1 h2).le
      · rw [← h1, ((hmap 0 ⟨le_rfl, zero_le_one⟩).1).2 (Or.inl rfl)]
    have hbdd : BddBelow (Set.range fun d => winProb b p d) :=
      ⟨0, by rintro _ ⟨d, rfl⟩; exact (hinv d).1⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ d, winProb b p d with hL
    have hL0 : 0 ≤ L := le_ciInf fun d => (hinv d).1
    have hLξ : L < ξ := (ciInf_le hbdd 0).trans_lt (hinv 0).2
    have hfix : levelMap b L = L := by
      have h1 : Tendsto (fun d => winProb b p (d + 1)) atTop (𝓝 L) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun d => winProb b p (d + 1)) atTop (𝓝 (levelMap b L)) := by
        simp only [hrec]
        exact (hcont.tendsto L).comp hlim
      exact tendsto_nhds_unique h2 h1
    rcases ((hmap L ⟨hL0, (hLξ.trans hξ1).le⟩).1).1 hfix with h | h | h
    · rwa [h] at hlim
    · linarith
    · linarith
  · -- at the threshold the probability stays `ξ`
    induction d with
    | zero => rw [hP0, hp]
    | succ d ih =>
      rw [hrec, ih]
      exact ((hmap ξ ⟨hξ0.le, hξ1.le⟩).1).2 (Or.inr (Or.inl rfl))
  · -- Bernoulli's inequality, twice
    obtain ⟨hx0, hx1⟩ := hx
    have hB1 : 1 + (b : ℝ) * (x - 1) ≤ x ^ b := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith) b
      simpa using this
    have hB2 : 1 + (b : ℝ) * (-x ^ b) ≤ (1 - x ^ b) ^ b := by
      have := one_add_mul_le_pow
        (show (-2 : ℝ) ≤ -x ^ b by linarith [pow_le_one₀ hx0 hx1 (n := b)]) b
      simpa [sub_eq_add_neg] using this
    have hxb : 0 ≤ 1 - x ^ b := by linarith [pow_le_one₀ hx0 hx1 (n := b)]
    refine ⟨?_, ?_⟩
    · rw [levelMap, sub_sub_cancel]
      exact pow_le_pow_left₀ hxb (by linarith) b
    · rw [levelMap]
      linarith

end Cslib.Algorithms.Lean.GameTree.RandomLeafThreshold
