/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.KnuthMooreLowerBound
public import MathlibExt.Probability.HoeffdingBounded

/-! # Random playouts

A program judges a move by playing many games at random after it and counting the wins. How far can
the share of won games be from the truth, and do more games help?

The leaves of a finite game tree are won or lost for the first player. The playout value $U(t)$ of a
position is computed from the leaves up: $1$ at a won leaf, $0$ at a lost leaf, and the mean of the
children's values at an inner position, with the value $0$ at an inner position without children.

* `playoutValue`, `playoutSum`: the playout value and the sum of the playout values of a list of
  positions.
* `playoutValue_bounds`: in a tree with $k \ge 1$ children at every inner position and all leaves at
  depth $d$, a position won for the first player has playout value at least $k^{-h_1}$ and a lost
  one at most $1 - k^{-h_2}$, where $h_1$ and $h_2$ are the numbers of levels at which the first and
  the second player move.
* `playoutValue_bounds_attained`: both bounds are reached, for every $k \ge 1$, every depth and
  either player at the root.
* `playouts_find_larger_playoutValue`: for two positions $s$ and $t$ with $U(t) \le U(s)$ and $2n$
  independent observations, $n$ from each position, with values in $[0, 1]$ and means $U(s)$ and
  $U(t)$, the sum from $s$ is strictly larger with probability at least
  $1 - \exp(-n(U(s) - U(t))^2)$.
* `playouts_prefer_losing_move`: for $b \ge 2$ and $m \ge 1$, a move after which the opponent has
  $b$ terminal replies, exactly one lost and $b - 1$ won for the first player, is lost and has
  playout value $1 - 1/b$; a won move with $m$ replies, each leaving a winning and a losing move,
  has playout value $1/2$; with $2n$ independent observations, $n$ from each move, with values in
  $[0, 1]$ and these means, the lost move has the strictly larger sum of observations with
  probability at least $1 - \exp(-n(1/2 - 1/b)^2)$, which tends to $1$ as $n$ grows for $b \ge 3$.

For $n \ge 1$ the same comparisons hold for the sample averages. When the observations are win
indicators, with values $0$ and $1$, these averages are the shares of games won. For $n = 0$ only
the empty sums are compared, and the lower probability bound is $0$. The two uniform-tree theorems
and the trees in the explicit example have no empty inner positions; the concentration theorem
permits arbitrary finite trees and only assumes their stated playout values as means.

**Reading.** When every inner position has at least one child, the playout value is the probability
of a win when both players move uniformly at random, and the indicators of a win in independent such
games are observations with values in $\{0, 1\}$ whose means are the playout values (not
formalized). Random playouts thus measure a position against an opponent who moves at random: a
single good reply of the opponent is diluted by the bad ones. With ten children everywhere, depth
four and the first player at the root, a won position can have the playout value $1/100$ and a lost
one $99/100$. When the playout values of two moves differ, the choice by the larger sum picks the
move of larger playout value with probability tending to $1$ as the number of playouts grows, and in
the example with $b \ge 3$ that move is the losing one; this is a statement on the limit, not a
monotonicity in $n$. To judge a move against the best play of the opponent, its evaluation must
account for the opponent's best replies rather than only for their uniform average. Nothing is
claimed on playouts by a trained policy or on tree policies that sample good moves more often.

## References

* W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2, applied to `-Zᵢ` (not read;
  unverified)
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, proof of
  Corollary 1.1 (not read; unverified)
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Section
  6.1, Theorem 6.1 (p. 92) and equation (6.3) in its proof (p. 93), page numbers of the free online
  edition (states the bound for a $1$-subgaussian bandit, an optimal arm $a$ and
  $1 \le m \le n / k$) (not read; unverified)
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory Real
open Cslib.Algorithms.Lean.AlphaBeta

namespace Cslib.Algorithms.Lean.RandomPlayouts

mutual
/-- **Playout value.** For a finite game tree whose leaves are won or lost for the first player, the
playout value $U(t)$ is defined from the leaves up:

1. at a won leaf, $U(t) = 1$, and at a lost leaf, $U(t) = 0$;
2. at an inner position, $U(t)$ is the sum of the playout values of its children divided by their
   number;
3. an inner position without children gets the value $0$, the quotient $0/0$; such positions do not
   occur in trees in which every inner position has at least one child.

The value does not depend on which player moves. When no inner position is without children, $U(t)$
is the probability that a game from $t$ in which both players move uniformly at random among the
children ends in a won leaf.

Source: introduced here. -/
noncomputable def playoutValue : GameTree Bool → ℝ
  | .leaf v => if v then 1 else 0
  | .node ts => playoutSum ts / ts.length

/-- **Sum of playout values.** For a finite list of game trees whose leaves are won or lost for the
first player, the sum of their playout values, $0$ for the empty list.

Source: introduced here. -/
noncomputable def playoutSum : List (GameTree Bool) → ℝ
  | [] => 0
  | t :: ts => playoutValue t + playoutSum ts
end

/-! ### Counting won and lost leaves -/

-- The sum over a list of children is the sum of their playout values.
private theorem playoutSum_eq : ∀ ts : List (GameTree Bool),
    playoutSum ts = (ts.map playoutValue).sum
  | [] => rfl
  | t :: ts => by rw [playoutSum, playoutSum_eq ts, List.map_cons, List.sum_cons]

-- The sum of one minus the playout values of a list of positions.
private theorem sum_map_one_sub (l : List (GameTree Bool)) :
    (l.map fun c ↦ 1 - playoutValue c).sum = l.length - (l.map playoutValue).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

-- A sum of natural numbers cast to the reals.
private theorem cast_sum_map (l : List (GameTree Bool)) (f : GameTree Bool → ℕ) :
    (((l.map f).sum : ℕ) : ℝ) = (l.map fun c ↦ (f c : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

-- Relabelling the leaves by the identity changes nothing.
private theorem map_id (t : GameTree Bool) : t.map id = t := by
  match t with
  | .leaf v => rfl
  | .node ts =>
      rw [GameTree.map_node]
      congr 1
      conv_rhs => rw [← List.map_id ts]
      exact List.map_congr_left fun c hc ↦ map_id c
termination_by t
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

-- In a uniform tree, `k ^ d` times the playout value is the number of won leaf occurrences, and
-- `k ^ d` times one minus it is the number of lost leaf occurrences.
private theorem count_leaves {k d : ℕ} (hk : 0 < k) {t : GameTree Bool} (ht : Uniform k d t) :
    (k : ℝ) ^ d * playoutValue t = ((leafValues t).countP (· ∈ ({true} : Finset Bool)) : ℕ) ∧
    (k : ℝ) ^ d * (1 - playoutValue t) =
      ((leafValues t).countP (· ∈ ({false} : Finset Bool)) : ℕ) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  induction ht with
  | leaf v => cases v <;> simp [playoutValue, leafValues]
  | @node d ts hlen hts ih =>
      have hl : (ts.length : ℝ) = k := by exact_mod_cast hlen
      rw [leafValues, countP_leafValuesList, countP_leafValuesList, cast_sum_map, cast_sum_map,
        playoutValue, playoutSum_eq, hl]
      constructor
      · calc (k : ℝ) ^ (d + 1) * ((ts.map playoutValue).sum / k)
            = (ts.map fun c ↦ (k : ℝ) ^ d * playoutValue c).sum := by
              rw [List.sum_map_mul_left, pow_succ]; field_simp
          _ = _ := congrArg List.sum (List.map_congr_left fun c hc ↦ (ih c hc).1)
      · calc (k : ℝ) ^ (d + 1) * (1 - (ts.map playoutValue).sum / k)
            = (ts.map fun c ↦ (k : ℝ) ^ d * (1 - playoutValue c)).sum := by
              rw [List.sum_map_mul_left, sum_map_one_sub, hl, pow_succ]; field_simp
          _ = _ := congrArg List.sum (List.map_congr_left fun c hc ↦ (ih c hc).2)

-- From a count of leaves to a bound on a playout value.
private theorem one_div_pow_le {k : ℝ} (hk : 0 < k) {a b d : ℕ} (hab : a + b = d) {x : ℝ}
    (h : k ^ a ≤ k ^ d * x) : 1 / k ^ b ≤ x := by
  rw [← hab, pow_add, mul_assoc] at h
  have ha : 0 < k ^ a := pow_pos hk a
  have hb : 0 < k ^ b := pow_pos hk b
  rw [div_le_iff₀ hb]
  have h' : k ^ a * 1 ≤ k ^ a * (k ^ b * x) := by rwa [mul_one]
  have := le_of_mul_le_mul_left h' ha
  linarith

/-- **In a finite game tree with $k \ge 1$ children at every inner position and all leaves at depth
$d$, a position won for the first player has playout value at least $k^{-h_1}$, and a lost one at
most $1 - k^{-h_2}$, where $h_1$ and $h_2$ are the numbers of levels at which the first and the
second player move.** Let $k \ge 1$ and $d \ge 0$ be integers. Let $t$ be a finite game tree whose
leaves are won or lost for the first player, in which the first player moves at the root when $p$ is
true and the second player when $p$ is false, the players alternating from one level to the next; a
position of the first player is won when one of its children is won, and a position of the second
player is won when all its children are won. Assume that every inner position has exactly $k$
children and that every leaf is at depth $d$. Let $h_1 = \lceil d/2 \rceil$ when the first player
moves at the root and $h_1 = \lfloor d/2 \rfloor$ otherwise, and $h_2 = d - h_1$. Let $U(t)$ be the
playout value: $1$ at a won leaf, $0$ at a lost leaf, and the mean of the children's values at an
inner position. Then:

1. if $t$ is won for the first player, $U(t) \ge k^{-h_1}$;
2. if $t$ is lost for the first player, $U(t) \le 1 - k^{-h_2}$.

Source: derived here. -/
theorem playoutValue_bounds {k d : ℕ} (hk : 0 < k) {t : GameTree Bool} (ht : Uniform k d t)
    (p : Bool) :
    let h₁ := if p then (d + 1) / 2 else d / 2
    (minimax p t = true → 1 / (k : ℝ) ^ h₁ ≤ playoutValue t) ∧
      (minimax p t = false → playoutValue t ≤ 1 - 1 / (k : ℝ) ^ (d - h₁)) := by
  intro h₁
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨cw, cl⟩ := count_leaves hk ht
  -- The counts of won and lost leaves of uniform trees.
  have hlo := cutLeaves_le_of_bot_lt (Q := ({true} : Finset Bool)) (lo := id)
    (fun i hi ↦ by cases i <;> simp_all) k d t ht
  have hhi := cutLeaves_le_of_lt_top (Q := ({false} : Finset Bool)) (hi := id)
    (fun i hi ↦ by cases i <;> simp_all) k d t ht
  rw [map_id] at hlo hhi
  simp only [cutLeaves, allLeaves] at hlo hhi
  have won : ∀ a b : ℕ, a + b = d →
      ((k ^ a : ℕ) ≤ (leafValues t).countP (· ∈ ({true} : Finset Bool))) →
        1 / (k : ℝ) ^ b ≤ playoutValue t := fun a b hab h ↦
    one_div_pow_le hk' hab (by rw [cw]; exact_mod_cast h)
  have lost : ∀ a b : ℕ, a + b = d →
      ((k ^ a : ℕ) ≤ (leafValues t).countP (· ∈ ({false} : Finset Bool))) →
        playoutValue t ≤ 1 - 1 / (k : ℝ) ^ b := fun a b hab h ↦ by
    have := one_div_pow_le hk' hab (x := 1 - playoutValue t) (by rw [cl]; exact_mod_cast h)
    linarith
  cases p with
  | true =>
    refine ⟨fun h ↦ won (d / 2) ((d + 1) / 2) (by omega) (hlo.1 (by simp [h])),
      fun h ↦ lost ((d + 1) / 2) (d - (d + 1) / 2) (by omega) (hhi.2 (by simp [h]))⟩
  | false =>
    refine ⟨fun h ↦ won ((d + 1) / 2) (d / 2) (by omega) (hlo.2 (by simp [h])),
      fun h ↦ lost (d / 2) (d - d / 2) (by omega) (hhi.1 (by simp [h]))⟩

/-! ### Trees that reach the bounds -/

-- The uniform tree of depth `d` with `k` children everywhere and the value `v` at every leaf.
@[nolint docBlame]
private def constTree (k : ℕ) (v : Bool) : ℕ → GameTree Bool
  | 0 => .leaf v
  | d + 1 => .node (List.replicate k (constTree k v d))

-- A won uniform tree of least playout value, with the player `p` at the root.
@[nolint docBlame]
private def lowTree (k : ℕ) : Bool → ℕ → GameTree Bool
  | _, 0 => .leaf true
  | true, d + 1 => .node (lowTree k false d :: List.replicate (k - 1) (constTree k false d))
  | false, d + 1 => .node (List.replicate k (lowTree k true d))

-- A lost uniform tree of largest playout value, with the player `p` at the root.
@[nolint docBlame]
private def highTree (k : ℕ) : Bool → ℕ → GameTree Bool
  | _, 0 => .leaf false
  | true, d + 1 => .node (List.replicate k (highTree k false d))
  | false, d + 1 => .node (highTree k true d :: List.replicate (k - 1) (constTree k true d))

-- The value of a nonempty list of copies of one position, for the player to move.
private theorem minimaxList_replicate (p : Bool) (t : GameTree Bool) (j : ℕ) :
    minimaxList p (List.replicate (j + 1) t) = minimax (!p) t := by
  induction j with
  | zero => cases p <;> simp [minimaxList]
  | succ j ih =>
    rw [List.replicate_succ]
    cases p <;> simp only [minimaxList] at ih ⊢ <;> rw [ih] <;> simp

-- The playout value of a sum of copies of one position.
private theorem playoutSum_replicate (t : GameTree Bool) (j : ℕ) :
    playoutSum (List.replicate j t) = j * playoutValue t := by
  induction j with
  | zero => simp [playoutSum]
  | succ j ih => rw [List.replicate_succ, playoutSum, ih]; push_cast; ring

-- The playout value of a position whose children are copies of one position.
private theorem playoutValue_replicate {k : ℕ} (hk : 0 < k) (t : GameTree Bool) :
    playoutValue (.node (List.replicate k t)) = playoutValue t := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [playoutValue, playoutSum_replicate, List.length_replicate]
  field_simp

-- The playout value of a position with one child `a` and `k - 1` copies of `c`.
private theorem playoutValue_cons_replicate {k : ℕ} (hk : 0 < k) (a c : GameTree Bool) :
    playoutValue (.node (a :: List.replicate (k - 1) c)) =
      (playoutValue a + (k - 1) * playoutValue c) / k := by
  rw [playoutValue, playoutSum, playoutSum_replicate, List.length_cons, List.length_replicate,
    Nat.sub_add_cancel hk, Nat.cast_sub hk]
  push_cast
  ring

-- The constant trees are uniform, have the value of their leaves and the matching playout value.
private theorem constTree_spec {k : ℕ} (hk : 0 < k) (v : Bool) (d : ℕ) :
    Uniform k d (constTree k v d) ∧ (∀ p, minimax p (constTree k v d) = v) ∧
      playoutValue (constTree k v d) = if v then 1 else 0 := by
  induction d with
  | zero => exact ⟨.leaf v, fun _ ↦ rfl, rfl⟩
  | succ d ih =>
    obtain ⟨hu, hm, hv⟩ := ih
    refine ⟨.node (by simp) fun t ht ↦ by rw [List.eq_of_mem_replicate ht]; exact hu,
      fun p ↦ ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [constTree, minimax, minimaxList_replicate, hm]
    · rw [constTree, playoutValue_replicate hk, hv]

-- The trees of least playout value are uniform and won.
private theorem lowTree_spec {k : ℕ} (hk : 0 < k) (d : ℕ) : ∀ p : Bool,
    Uniform k d (lowTree k p d) ∧ minimax p (lowTree k p d) = true ∧
      playoutValue (lowTree k p d) = 1 / (k : ℝ) ^ (if p then (d + 1) / 2 else d / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  induction d with
  | zero => intro p; cases p <;> exact ⟨.leaf true, rfl, by simp [lowTree, playoutValue]⟩
  | succ d ih =>
    obtain ⟨hcu, -, hcv⟩ := constTree_spec hk false d
    intro p
    cases p with
    | true =>
      obtain ⟨hu, hm, hv⟩ := ih false
      refine ⟨.node (by simp; omega) fun t ht ↦ ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact hu
        · rw [List.eq_of_mem_replicate ht]; exact hcu
      · simp only [lowTree, minimax, minimaxList, hm]
        simp
      · rw [lowTree, playoutValue_cons_replicate hk, hv, hcv]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
        rw [show (d + 1 + 1) / 2 = d / 2 + 1 by omega, pow_succ, div_div]
    | false =>
      obtain ⟨hu, hm, hv⟩ := ih true
      refine ⟨.node (by simp) fun t ht ↦ by rw [List.eq_of_mem_replicate ht]; exact hu, ?_, ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [lowTree, minimax, minimaxList_replicate]
        exact hm
      · rw [lowTree, playoutValue_replicate hk, hv]
        simp

-- The trees of largest playout value are uniform and lost.
private theorem highTree_spec {k : ℕ} (hk : 0 < k) (d : ℕ) : ∀ p : Bool,
    Uniform k d (highTree k p d) ∧ minimax p (highTree k p d) = false ∧
      playoutValue (highTree k p d) = 1 - 1 / (k : ℝ) ^ (if p then d / 2 else (d + 1) / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  induction d with
  | zero => intro p; cases p <;> exact ⟨.leaf false, rfl, by simp [highTree, playoutValue]⟩
  | succ d ih =>
    obtain ⟨hcu, -, hcv⟩ := constTree_spec hk true d
    intro p
    cases p with
    | true =>
      obtain ⟨hu, hm, hv⟩ := ih false
      refine ⟨.node (by simp) fun t ht ↦ by rw [List.eq_of_mem_replicate ht]; exact hu, ?_, ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [highTree, minimax, minimaxList_replicate]
        exact hm
      · rw [highTree, playoutValue_replicate hk, hv]
        simp
    | false =>
      obtain ⟨hu, hm, hv⟩ := ih true
      refine ⟨.node (by simp; omega) fun t ht ↦ ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact hu
        · rw [List.eq_of_mem_replicate ht]; exact hcu
      · simp only [highTree, minimax, minimaxList, hm]
        simp
      · rw [highTree, playoutValue_cons_replicate hk, hv, hcv]
        simp only [↓reduceIte, mul_one, Bool.false_eq_true]
        rw [show (d + 1 + 1) / 2 = d / 2 + 1 by omega, pow_succ]
        field_simp
        ring

/-- **For every $k \ge 1$, every depth $d$ and either player at the root, some finite game tree with
$k$ children at every inner position and all leaves at depth $d$ is won for the first player with
playout value exactly $k^{-h_1}$, and some such tree is lost with playout value exactly
$1 - k^{-h_2}$.** Let $k \ge 1$ and $d \ge 0$ be integers, let the first player move at the root
when $p$ is true and the second player when $p$ is false, the players alternating; a position of the
first player is won when one of its children is won, and a position of the second player is won when
all its children are won. Let $h_1 = \lceil d/2 \rceil$ when the first player moves at the root and
$h_1 = \lfloor d/2 \rfloor$ otherwise, and $h_2 = d - h_1$. Let $U$ be the playout value: $1$ at a
won leaf, $0$ at a lost leaf, and the mean of the children's values at an inner position. Then:

1. some game tree in which every inner position has exactly $k$ children and every leaf is at depth
   $d$ is won for the first player and has $U = k^{-h_1}$;
2. some such game tree is lost for the first player and has $U = 1 - k^{-h_2}$.

Source: derived here. -/
theorem playoutValue_bounds_attained {k : ℕ} (hk : 0 < k) (d : ℕ) (p : Bool) :
    let h₁ := if p then (d + 1) / 2 else d / 2
    (∃ t : GameTree Bool, Uniform k d t ∧ minimax p t = true ∧
      playoutValue t = 1 / (k : ℝ) ^ h₁) ∧
    ∃ t : GameTree Bool, Uniform k d t ∧ minimax p t = false ∧
      playoutValue t = 1 - 1 / (k : ℝ) ^ (d - h₁) := by
  intro h₁
  obtain ⟨lu, lm, lv⟩ := lowTree_spec hk d p
  obtain ⟨hu, hm, hv⟩ := highTree_spec hk d p
  refine ⟨⟨lowTree k p d, lu, lm, lv⟩, highTree k p d, hu, hm, hv.trans ?_⟩
  cases p
  · simp only [h₁, Bool.false_eq_true, ↓reduceIte, show d - d / 2 = (d + 1) / 2 by omega]
  · simp only [h₁, ↓reduceIte, show d - (d + 1) / 2 = d / 2 by omega]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- Hoeffding's inequality for the variables `Xᵢ` and `1 - Yᵢ`: the sum of the `Xᵢ` is at most the
-- sum of the `Yᵢ` with probability at most `exp (-n (a - c)²)`.
private theorem sum_le_sum_le_aux {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hind : iIndepFun (Sum.elim X Y) μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hY : ∀ i, AEMeasurable (Y i) μ) (hX01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    (hY01 : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 1) {a c : ℝ} (ha : ∀ i, μ[X i] = a)
    (hc : ∀ i, μ[Y i] = c) (hca : c ≤ a) :
    μ.real {ω | ∑ i, X i ω ≤ ∑ i, Y i ω} ≤ exp (-(n * (a - c) ^ 2)) ∧
      1 - exp (-(n * (a - c) ^ 2)) ≤ μ.real {ω | ∑ i, Y i ω < ∑ i, X i ω} := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  -- The `2 n` variables `Xᵢ` and `1 - Yᵢ`, indexed by `Fin (n + n)`.
  let W : Fin n ⊕ Fin n → Ω → ℝ := Sum.elim X fun i ω ↦ 1 - Y i ω
  let g : Fin n ⊕ Fin n → ℝ → ℝ := Sum.elim (fun _ x ↦ x) fun _ x ↦ 1 - x
  have hW : iIndepFun W μ := by
    have h := hind.comp g (fun j ↦ by
      rcases j with j | j
      · exact measurable_id
      · exact measurable_const.sub measurable_id)
    convert h using 1
    funext j ω
    rcases j with j | j <;> rfl
  let e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let Z : Fin (n + n) → Ω → ℝ := fun j ↦ W (e j)
  have hZ : iIndepFun Z μ := hW.precomp e.injective
  have hWmeas : ∀ j, AEMeasurable (W j) μ := fun j ↦ by
    rcases j with j | j
    · exact hX j
    · exact aemeasurable_const.sub (hY j)
  have hW01 : ∀ j, ∀ᵐ ω ∂μ, W j ω ∈ Set.Icc 0 1 := fun j ↦ by
    rcases j with j | j
    · exact hX01 j
    · filter_upwards [hY01 j] with ω h
      exact ⟨by simp only [W, Sum.elim_inr]; linarith [h.2], by
        simp only [W, Sum.elim_inr]; linarith [h.1]⟩
  have hYint : ∀ i, Integrable (Y i) μ := fun i ↦ by
    refine Integrable.of_bound (hY i).aestronglyMeasurable 1 ?_
    filter_upwards [hY01 i] with ω h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hWmean : ∀ j, μ[W j] = Sum.elim (fun _ ↦ a) (fun _ ↦ 1 - c) j := fun j ↦ by
    rcases j with j | j
    · exact ha j
    · simp only [W, Sum.elim_inr]
      rw [integral_sub (integrable_const 1) (hYint j), hc j, integral_const, probReal_univ,
        one_smul]
  -- Sums over `Fin (n + n)` are sums over the two copies of `Fin n`.
  have hsum : ∀ F : Fin n ⊕ Fin n → ℝ, ∑ j : Fin (n + n), F (e j) = ∑ j, F j := fun F ↦
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hZsum : ∀ ω, ∑ j, Z j ω = ∑ i, X i ω + (n - ∑ i, Y i ω) := fun ω ↦ by
    rw [hsum (fun j ↦ W j ω), Fintype.sum_sum_type]
    simp only [W, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hZmean : ∑ j, μ[Z j] = n * a + n * (1 - c) := by
    rw [hsum (fun j ↦ μ[W j]), Fintype.sum_sum_type]
    simp only [hWmean, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hs : NullMeasurableSet {ω | ∑ i, X i ω ≤ ∑ i, Y i ω} μ :=
    nullMeasurableSet_le (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i)
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ hY i)
  have hfirst : μ.real {ω | ∑ i, X i ω ≤ ∑ i, Y i ω} ≤ exp (-(n * (a - c) ^ 2)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, neg_zero, exp_zero]
      exact measureReal_le_one
    have hhoeff := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le hZ
      (fun j ↦ hWmeas (e j)) (fun j ↦ hW01 (e j)) (t := (a - c) / 2) (by linarith)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hexp : exp (-2 * ((n + n : ℕ) : ℝ) * ((a - c) / 2) ^ 2 / (1 - 0) ^ 2) =
        exp (-(n * (a - c) ^ 2)) := by
      congr 1; push_cast; ring
    rw [hexp] at hhoeff
    refine (measureReal_mono (fun ω hω ↦ ?_)).trans hhoeff
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hZsum, hZmean]
    push_cast
    rw [show (1 / ((n : ℝ) + n)) * (∑ i, X i ω + (n - ∑ i, Y i ω)) -
        (1 / ((n : ℝ) + n)) * (n * a + n * (1 - c)) =
        (∑ i, X i ω - ∑ i, Y i ω) / (2 * n) - (a - c) / 2 by field_simp; ring]
    have : (∑ i, X i ω - ∑ i, Y i ω) / (2 * n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  refine ⟨hfirst, ?_⟩
  have hcompl : {ω | ∑ i, Y i ω < ∑ i, X i ω} = {ω | ∑ i, X i ω ≤ ∑ i, Y i ω}ᶜ := by
    ext ω; simp
  rw [hcompl, measureReal_compl₀ hs, probReal_univ]
  linarith

/-- **For two positions $s$ and $t$ with $U(t) \le U(s)$ and $2n$ independent observations, $n$ from
each position, with values in $[0, 1]$ and means $U(s)$ and $U(t)$, the sum from $s$ is at most the
sum from $t$ with probability at most $\exp(-n(U(s) - U(t))^2)$, and it is strictly larger with
probability at least $1 - \exp(-n(U(s) - U(t))^2)$.** Let $s$ and $t$ be finite game trees whose
leaves are won or lost for the first player, with playout values $U(s)$ and $U(t)$ such that
$U(t) \le U(s)$; the playout value is $1$ at a won leaf, $0$ at a lost leaf, the mean of the
children's values at an inner position, and $0$ at an inner position without children. Let $n \ge 0$
and let $X_1, \dots, X_n, Y_1, \dots, Y_n$ be independent real random variables on a probability
space, with values in $[0, 1]$ almost surely, the observations from $s$ and from $t$, with means
$\mathbb E X_i = U(s)$ and $\mathbb E Y_i = U(t)$. Then:

1. $\Pr\left(\sum_i X_i \le \sum_i Y_i\right) \le \exp\left(-n\,(U(s) - U(t))^2\right)$;
2. $\Pr\left(\sum_i Y_i < \sum_i X_i\right) \ge 1 - \exp\left(-n\,(U(s) - U(t))^2\right)$.

For $n \ge 1$ the same comparisons hold for the sample averages. When the observations are win
indicators, with values $0$ and $1$, these averages are the shares of games won. For $n = 0$ only
the empty sums are compared, and the lower probability bound is $0$.

Source: derived here, except that the bounds follow from the lower tail of Hoeffding's inequality
for averages of bounded independent variables, applied to the $2n$ observations $X_i$ and $1 - Y_i$:
W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2, applied to `-Zᵢ` (not read;
unverified); F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1,
proof of Corollary 1.1 (not read; unverified). For observations identically distributed within each
position, the bound is also obtained, after doubling the observations, from T. Lattimore and Cs.
Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Section 6.1, Theorem 6.1 (p. 92)
and equation (6.3) in its proof (p. 93), page numbers of the free online edition (states the bound
for a $1$-subgaussian bandit, an optimal arm $a$ and $1 \le m \le n / k$) (not read; unverified). -/
theorem playouts_find_larger_playoutValue {s t : GameTree Bool}
    (hst : playoutValue t ≤ playoutValue s) {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hind : iIndepFun (Sum.elim X Y) μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hY : ∀ i, AEMeasurable (Y i) μ) (hX01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    (hY01 : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 1) (hXs : ∀ i, μ[X i] = playoutValue s)
    (hYt : ∀ i, μ[Y i] = playoutValue t) :
    μ.real {ω | ∑ i, X i ω ≤ ∑ i, Y i ω} ≤
        exp (-(n * (playoutValue s - playoutValue t) ^ 2)) ∧
      1 - exp (-(n * (playoutValue s - playoutValue t) ^ 2)) ≤
        μ.real {ω | ∑ i, Y i ω < ∑ i, X i ω} :=
  sum_le_sum_le_aux hind hX hY hX01 hY01 hXs hYt hst

/-- **For $b \ge 2$ and $m \ge 1$, a move after which the opponent has $b$ terminal replies, exactly
one lost and $b - 1$ won for the first player, is lost for the first player and has playout value
$1 - 1/b$; a move after which every one of $m$ replies leaves the first player a winning and a
losing move is won and has playout value $1/2$; with $2n$ independent observations, $n$ from each
move, with values in $[0, 1]$ and the playout values as means, the lost move has the strictly larger
sum of observations with probability at least $1 - \exp(-n(1/2 - 1/b)^2)$, and for $b \ge 3$ this
bound tends to $1$ as $n$ grows.** Let $b \ge 2$ and $m \ge 1$ be integers. Let $A$ be the position
of the second player with $b$ leaves, one lost and $b - 1$ won for the first player, and $B$ the
position of the second player with $m$ children, each a position of the first player with one won
and one lost leaf. A position of the first player is won when one of its children is won, a position
of the second player is won when all its children are won, and a position is lost when it is not
won. Let $U$ be the playout value: $1$ at a won leaf, $0$ at a lost leaf, and the mean of the
children's values at an inner position. Then:

1. $A$ is lost and $B$ is won for the first player, and the position of the first player with the
   children $A$ and $B$ is won;
2. $U(A) = 1 - 1/b$ and $U(B) = 1/2$;
3. for $n \ge 0$ and independent real random variables $X_1, \dots, X_n, Y_1, \dots, Y_n$ on a
   probability space, with values in $[0, 1]$ almost surely and means $\mathbb E X_i = U(A)$ and
   $\mathbb E Y_i = U(B)$, the observations from $A$ and from $B$,
   $\Pr\left(\sum_i Y_i < \sum_i X_i\right) \ge 1 - \exp(-n(1/2 - 1/b)^2)$;
4. if $b \ge 3$, then $1 - \exp(-n(1/2 - 1/b)^2) \to 1$ as $n \to \infty$.

For $b = 2$ or $n = 0$ the bound of item 3 is $0$. For $n \ge 1$ the same comparisons hold for the
sample averages. When the observations are win indicators, with values $0$ and $1$, these averages
are the shares of games won. For $n = 0$ only the empty sums are compared, and the lower probability
bound is $0$.

Source: derived here, except that item 3 is a case of the lower tail of Hoeffding's inequality for
averages of bounded independent variables, applied to the $2n$ observations $X_i$ and $1 - Y_i$: W.
Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2, applied to `-Zᵢ` (not read; unverified);
F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, proof of
Corollary 1.1 (not read; unverified). For observations identically distributed within each position,
the bound is also obtained, after doubling the observations, from T. Lattimore and Cs. Szepesvári,
*Bandit Algorithms*, Cambridge University Press, 2020, Section 6.1, Theorem 6.1 (p. 92) and equation
(6.3) in its proof (p. 93), page numbers of the free online edition (states the bound for a
$1$-subgaussian bandit, an optimal arm $a$ and $1 \le m \le n / k$) (not read; unverified). -/
theorem playouts_prefer_losing_move {b m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) :
    let A : GameTree Bool := .node (.leaf false :: List.replicate (b - 1) (.leaf true))
    let B : GameTree Bool := .node (List.replicate m (.node [.leaf true, .leaf false]))
    minimax false A = false ∧ minimax false B = true ∧ minimax true (.node [A, B]) = true ∧
      playoutValue A = 1 - 1 / b ∧ playoutValue B = 1 / 2 ∧
      (∀ {n : ℕ} {X Y : Fin n → Ω → ℝ}, iIndepFun (Sum.elim X Y) μ →
        (∀ i, AEMeasurable (X i) μ) → (∀ i, AEMeasurable (Y i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1) → (∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 1) →
        (∀ i, μ[X i] = playoutValue A) → (∀ i, μ[Y i] = playoutValue B) →
        1 - exp (-(n * (1 / 2 - 1 / b) ^ 2)) ≤ μ.real {ω | ∑ i, Y i ω < ∑ i, X i ω}) ∧
      (3 ≤ b → Tendsto (fun n : ℕ ↦ 1 - exp (-(n * (1 / 2 - 1 / (b : ℝ)) ^ 2))) atTop (𝓝 1)) := by
  intro A B
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hA : playoutValue A = 1 - 1 / b := by
    have h := playoutValue_cons_replicate (k := b) (by omega) (.leaf false) (.leaf true)
    rw [h]
    simp only [playoutValue, Bool.false_eq_true, ↓reduceIte, mul_one, zero_add]
    field_simp
  have hB : playoutValue B = 1 / 2 := by
    rw [playoutValue_replicate hm]
    simp [playoutValue, playoutSum]
  have hAl : minimax false A = false := by simp [A, minimax, minimaxList]
  have hBw : minimax false B = true := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [minimax, minimaxList_replicate]
    simp [minimax, minimaxList]
  refine ⟨hAl, hBw, ?_, hA, hB, fun {n X Y} hind hX hY hX01 hY01 hXA hYB ↦ ?_, fun h3 ↦ ?_⟩
  · simp [minimax, minimaxList, hBw]
  · have hle : playoutValue B ≤ playoutValue A := by
      rw [hA, hB, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hb0]
      linarith
    have h := (playouts_find_larger_playoutValue hle hind hX hY hX01 hY01 hXA hYB).2
    rwa [hA, hB, show 1 - 1 / (b : ℝ) - 1 / 2 = 1 / 2 - 1 / b by ring] at h
  · have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast h3
    have hpos : 0 < (1 / 2 - 1 / (b : ℝ)) ^ 2 := by
      have : 1 / (b : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hb0 (by norm_num)]; linarith
      positivity
    have h0 : Tendsto (fun n : ℕ ↦ exp (-(n * (1 / 2 - 1 / (b : ℝ)) ^ 2))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

end Cslib.Algorithms.Lean.RandomPlayouts
