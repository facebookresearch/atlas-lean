/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineConvexLowerBound
public import MathlibExt.Analysis.Convex.OnlineGradientDescent
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Field.GeomSum
import CSLibExt.MachineLearning.OnlineGradientDescentStepLowerBound
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# What restarts cost

A strategy that needs the horizon to be tuned can run without it: restart it on longer and longer
blocks, each time tuned to the length of the block. What is lost?

The rounds $t = 0, 1, 2, \dots$ are cut into consecutive blocks of positive lengths $L_0, L_1,
\dots$, and block $k$ starts at round $S_k = L_0 + \dots + L_{k-1}$. For a fixed comparator, let
$g(t)$ be the loss of the restarted learner at round $t$ minus the loss of the comparator. If the
strategy tuned to a horizon $L$ has regret at most $b(L)$ after every number $n \le L$ of rounds of
its run, then $\sum_{t < n} g(S_k + t) \le b(L_k)$ for every block $k$ and every $n \le L_k$. The
theorems on sums use only these block bounds.

* `blockStart`: the first round $S_k$ of block $k$.
* `restartConstant`: $C(a, q) = (q(q - 1))^a/(q^a - 1)$.
* `impulses`: the sequence that is $b_k$ at round $S_k$ and $0$ elsewhere.
* `restart_power`: for blocks of lengths $q^k$, with $q \ge 2$ an integer, and block bounds
  $c(q^k)^a$ with $a > 0$, the sum over the first $T \ge 1$ rounds is at most $c\,C(a, q)\,T^a$. For
  $c \ge 0$ the impulses $b_k = c(q^k)^a$ satisfy every block bound, and their sum over the first
  $T = S_K + 1$ rounds, divided by $T^a$, tends to $c\,C(a, q)$; so for $c > 0$ the factor $C(a, q)$
  cannot be lowered in this argument.
* `restartConstant_half`: for square-root bounds, $a = 1/2$, and real $q > 1$, $C(1/2, q) \ge
  \varphi^2\sqrt\varphi$ with $\varphi = (1 + \sqrt5)/2$, with equality exactly at $q = \varphi^2$;
  $C(1/2, 2) = 2 + \sqrt2$, $C(1/2, 3) = (3\sqrt2 + \sqrt6)/2$, and $q = 3$ is the best integer.
* `restart_log_geometric`: for blocks of lengths $2^{k+1}$ and block bounds $c\log L_k$, the sum
  over the first $T$ rounds is at most $c\log2\,(K + 1)(K + 2)/2$ when round $T - 1$ lies in block
  $K$; the impulses reach this value, and for $c > 0$ it is more than $(K + 1)/2$ times $c\log T$.
* `restart_log_doubleExp`: for blocks of lengths $2^{2^k}$, that is $2, 4, 16, 256, \dots$, and
  block bounds $c\log L_k$, the sum over the first $T \ge 2$ rounds is at most $4c\log T$.
* `ogdAlg`: a constant-step update against signs; for $D, G, \eta \ge 0$ it is projected online
  gradient descent on $[-D/2, D/2]$.
* `blockIndex`: the block of a round.
* `restarted`: an algorithm restarted at the first round of every block.
* `ogd_restarts`: on the signs that are all $+1$, online gradient descent on $[-1, 1]$ restarted on
  blocks of lengths $4^k$ with steps $2^{-k}$ has regret $(2^{K+1} + K)/2$ at $T = 4^K$, and the
  step $2^{-K} = 1/\sqrt T$ has regret $(2^K + 1)/2$; the ratio of the two tends to $2$.

**Reading.** Let a strategy, tuned to a horizon $L$, have regret at most $cL^a$ with $a > 0$ after
every number $n \le L$ of rounds of its run. Restarted on blocks of lengths $q^k$, with $q \ge 2$ an
integer, it has regret at most $c\,C(a, q)\,T^a$ at every $T \ge 1$; for $c > 0$, no smaller factor
than $C(a, q)$ follows from the block bounds alone. For square-root bounds the best real ratio is
$q = \varphi^2$, with constant $\varphi^2\sqrt\varphi$; $q = 2$ gives $2 + \sqrt2$ and the best
integer $q = 3$ gives $(3\sqrt2 + \sqrt6)/2$. For bounds $c\log L$ with $c > 0$, blocks of lengths
$2^{k+1}$ give $c\log2\,(K + 1)(K + 2)/2$, a value that the impulses reach and that is more than
$(K + 1)/2$ times $c\log T$, while blocks of lengths $2^{2^k}$ keep the bound at most $4c\log T$ for
$T \ge 2$. A learner can lose in this way: on the signs that are all $+1$, online gradient descent
restarted on blocks of lengths $4^k$ pays $(2^{K+1} + K)/2$ at $T = 4^K$, against $(2^K + 1)/2$ for
the step $2^{-K} = 1/\sqrt T$.



## References

* N. Cesa-Bianchi, Y. Freund, D. Haussler, D. P. Helmbold, R. E. Schapire and M. K. Warmuth, *How to
  use expert advice*, Journal of the ACM 44 (1997), 427–485, for the doubling trick.
* L. Besson and E. Kaufmann, *What doubling tricks can and can't do for multi-armed bandits*,
  preprint, arXiv:1803.06971, 2018, for the geometric-restart constant factor when $0<a<1$ and its
  optimization, including $q=\varphi^2$ for $a=1/2$; the logarithmic penalty of geometric
  restarting; and the doubly exponential logarithmic factor $4$ for the ratio $2$. The declarations
  here give exact finite-horizon statements for the displayed block lengths.
* A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017 (authors'
  version of 13 December 2016, Exercise 18.5), for the factor $2 + \sqrt2$ of the doubling trick.
* M. Zinkevich, *Online convex programming and generalized infinitesimal gradient ascent*,
  Proceedings of the 20th International Conference on Machine Learning (ICML), 2003, for online
  gradient descent.
-/

@[expose] public section

namespace Cslib.MachineLearning.RestartSchedules

open Finset Real Filter Topology
open scoped goldenRatio

/-- **The first round of a block.** For natural numbers $L_0, L_1, \dots$, the lengths of
consecutive blocks of rounds, block $k$ starts at round $S_k = L_0 + \dots + L_{k-1}$, with $S_0 =
0$, and has the rounds $S_k \le t < S_{k+1}$; it is empty when $L_k = 0$.

Source: the blocks of the doubling trick of N. Cesa-Bianchi, Y. Freund, D. Haussler, D. P. Helmbold,
R. E. Schapire and M. K. Warmuth, *How to use expert advice*, Journal of the ACM 44 (1997), 427–485;
written here as notation for any lengths. -/
def blockStart (L : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ range k, L j

/-- **The constant of restarts on blocks of geometric lengths.** For real numbers $a$ and $q$, $C(a,
q) = (q(q - 1))^a/(q^a - 1)$, with the total real-power convention on arbitrary real bases,
including negative bases, and the convention $x/0 = 0$; for $a = 1/2$ and $q > 1$ it is $\sqrt{q(q -
1)}/(\sqrt q - 1)$.

Source: in substance, for $0 < a < 1$ and $q > 1$, the constant factor of restarts on blocks of
geometric lengths is in L. Besson and E. Kaufmann, *What doubling tricks can and can't do for
multi-armed bandits*, preprint, arXiv:1803.06971, 2018; written here as notation for all real $a$
and $q$. -/
noncomputable def restartConstant (a q : ℝ) : ℝ := (q * (q - 1)) ^ a / (q ^ a - 1)

/-- **Regrets placed at the first rounds of the blocks.** For block lengths $L_0, L_1, \dots$, block
starts $S_k = L_0 + \dots + L_{k-1}$ and real numbers $b_k$, the sequence whose value at round $t$
is the sum of the $b_k$ over the blocks $k \le t$ with $S_k = t$: with positive lengths it is $b_k$
at round $S_k$ and $0$ at the other rounds.

Source: introduced here as notation. -/
noncomputable def impulses (L : ℕ → ℕ) (b : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ range (t + 1), if blockStart L k = t then b k else 0


-- The rounds before block `K` are the blocks `k < K`.
private theorem sum_range_blockStart (L : ℕ → ℕ) (g : ℕ → ℝ) (K : ℕ) :
    ∑ t ∈ range (blockStart L K), g t =
      ∑ k ∈ range K, ∑ t ∈ range (L k), g (blockStart L k + t) := by
  induction K with
  | zero => simp [blockStart]
  | succ K ih =>
    rw [sum_range_succ, ← ih, show blockStart L (K + 1) = blockStart L K + L K from
      sum_range_succ _ _, sum_range_add]

-- The sum over the first `T` rounds is at most the sum of the block bounds of the blocks it meets.
private theorem sum_le_sum_blocks (L : ℕ → ℕ) (g : ℕ → ℝ) (b : ℕ → ℝ)
    (hg : ∀ k, ∀ n ≤ L k, ∑ t ∈ range n, g (blockStart L k + t) ≤ b k) {K T : ℕ}
    (hK : blockStart L K ≤ T) (hT : T ≤ blockStart L (K + 1)) :
    ∑ t ∈ range T, g t ≤ ∑ k ∈ range (K + 1), b k := by
  have hS : blockStart L (K + 1) = blockStart L K + L K := sum_range_succ _ _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [sum_range_add, sum_range_blockStart, sum_range_succ]
  refine add_le_add (sum_le_sum fun k _ => hg k (L k) le_rfl) (hg K n ?_)
  omega

-- With positive block lengths, block `k` starts at or after round `k`.
private theorem le_blockStart {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) (k : ℕ) : k ≤ blockStart L k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    rw [show blockStart L (k + 1) = blockStart L k + L k from sum_range_succ _ _]
    have := hL k
    omega

-- With positive block lengths, the block starts increase strictly.
private theorem blockStart_strictMono {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) :
    StrictMono (blockStart L) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [show blockStart L (k + 1) = blockStart L k + L k from sum_range_succ _ _]
    have := hL k
    omega

-- Every `T ≥ 1` lies in a block: some `K` has `S_K < T ≤ S_{K+1}`.
private theorem exists_block {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {T : ℕ} (hT : 1 ≤ T) :
    ∃ K, blockStart L K < T ∧ T ≤ blockStart L (K + 1) := by
  classical
  have hex : ∃ K, T ≤ blockStart L (K + 1) := ⟨T, by have := le_blockStart hL (T + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    simp [blockStart]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := Nat.find_min hex (show m < Nat.find hex by omega)
    rw [hm]
    omega

-- The sum of the impulses over the first `T` rounds is the sum of the `b_k` of the blocks that
-- start before `T`.
private theorem sum_impulses {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) (b : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, impulses L b t = ∑ k ∈ range T, if blockStart L k < T then b k else 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih, impulses, sum_range_succ (fun k => if blockStart L k < T + 1 then _
      else _), sum_range_succ (fun k => if blockStart L k = T then _ else _), ← add_assoc,
      ← sum_add_distrib]
    have hT := le_blockStart hL T
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      by_cases h1 : blockStart L k < T
      · simp [h1, show blockStart L k < T + 1 by omega, show blockStart L k ≠ T by omega]
      · by_cases h2 : blockStart L k = T
        · simp [h2]
        · simp [h1, h2, show ¬ blockStart L k < T + 1 by omega]
    · by_cases h : blockStart L T = T
      · simp [h]
      · simp [h, show ¬ blockStart L T < T + 1 by omega]

-- If round `T - 1` lies in block `K`, the blocks starting before `T` are exactly `k ≤ K`.
private theorem sum_impulses_block {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) (b : ℕ → ℝ) {K T : ℕ}
    (hK : blockStart L K < T) (hT : T ≤ blockStart L (K + 1)) :
    ∑ t ∈ range T, impulses L b t = ∑ k ∈ range (K + 1), b k := by
  rw [sum_impulses hL]
  have hmono := blockStart_strictMono hL
  have hKT : K + 1 ≤ T := by have := le_blockStart hL K; omega
  rw [← sum_range_add_sum_Ico _ hKT]
  have h2 : ∑ k ∈ Ico (K + 1) T, (if blockStart L k < T then b k else 0) = 0 :=
    sum_eq_zero fun k hk => by
      have : blockStart L (K + 1) ≤ blockStart L k := hmono.monotone (mem_Ico.1 hk).1
      simp [show ¬ blockStart L k < T by omega]
  rw [h2, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have : blockStart L k ≤ blockStart L K := hmono.monotone (by have := mem_range.1 hk; omega)
  simp [show blockStart L k < T by omega]

-- The impulses satisfy the block bounds when every `b_k` is nonnegative.
private theorem impulses_block_le {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {b : ℕ → ℝ}
    (hb : ∀ k, 0 ≤ b k) (k n : ℕ) (hn : n ≤ L k) :
    ∑ t ∈ range n, impulses L b (blockStart L k + t) ≤ b k := by
  have hS : blockStart L (k + 1) = blockStart L k + L k := sum_range_succ _ _
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using hb k
  have e := sum_range_add (impulses L b) (blockStart L k) n
  rw [sum_impulses_block hL b (K := k) (by omega) (by omega)] at e
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [blockStart, range_zero, sum_empty, zero_add] at e ⊢
    rw [← e]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hS' : blockStart L (m + 1) ≤ blockStart L (m + 1) := le_rfl
    rw [sum_impulses_block hL b (K := m) (blockStart_strictMono hL (Nat.lt_succ_self m))
      hS'] at e
    rw [sum_range_succ] at e
    linarith


-- The start of block `k` for the lengths `q^k`: `S_k = (q^k - 1)/(q - 1)`.
private theorem blockStart_pow {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (blockStart (q ^ ·) k : ℝ) = ((q : ℝ) ^ k - 1) / ((q : ℝ) - 1) := by
  have hq1 : (q : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [blockStart, Nat.cast_sum]
  push_cast
  exact geom_sum_eq hq1 k

-- The sum of the block bounds `c (q^k)^a` over the blocks `k ≤ K`.
private theorem sum_block_bounds (q : ℕ) (a c : ℝ) (K : ℕ) (hqa : (q : ℝ) ^ a ≠ 1) :
    ∑ k ∈ range (K + 1), c * ((q : ℝ) ^ k) ^ a =
      c * (((q : ℝ) ^ a) ^ (K + 1) - 1) / ((q : ℝ) ^ a - 1) := by
  rw [← mul_sum, sum_congr rfl fun k _ => (rpow_pow_comm (Nat.cast_nonneg q) a k).symm,
    geom_sum_eq hqa, mul_div_assoc]

/-- **For blocks of lengths $q^k$ with an integer $q \ge 2$ and block bounds $c(q^k)^a$ with $a >
0$, the sum over the first $T \ge 1$ rounds is at most $c\,C(a, q)\,T^a$, and for $c > 0$ no smaller
factor than $C(a, q)$ follows from the block bounds.** Let $q \ge 2$ be an integer, $a > 0$ and $c$
real numbers, and $S_k = 1 + q + \dots + q^{k-1}$ the first round of block $k$. Then:

1. for every real sequence $g$ with $\sum_{t < n} g(S_k + t) \le c(q^k)^a$ for every block $k$ and
   every $n \le q^k$, and for every $T \ge 1$, $\sum_{t < T} g(t) \le c\,C(a, q)\,T^a$, where $C(a,
   q) = (q(q - 1))^a/(q^a - 1)$;
2. if $c \ge 0$, the sequence $g^*$ that is $c(q^k)^a$ at round $S_k$ and $0$ elsewhere satisfies
   these block bounds;
3. $\bigl(\sum_{t < S_K + 1} g^*(t)\bigr)/(S_K + 1)^a$ tends to $c\,C(a, q)$ as $K \to \infty$.

So for $c > 0$ the factor $C(a, q)$ cannot be lowered in this argument: there is a sequence that
satisfies the hypothesis on every block and reaches the bound in the limit. This says nothing about
the regret of a particular learner.

Source: the doubling trick of N. Cesa-Bianchi, Y. Freund, D. Haussler, D. P. Helmbold, R. E.
Schapire and M. K. Warmuth, *How to use expert advice*, Journal of the ACM 44 (1997), 427–485. In
substance, item 1 for $0 < a < 1$, with its constant factor, is in L. Besson and E. Kaufmann, *What
doubling tricks can and can't do for multi-armed bandits*, preprint, arXiv:1803.06971, 2018. Derived
here: the exact finite-horizon form of item 1 for block lengths $q^k$, including its extension to
$a\ge1$, and items 2 and 3, with their proofs. -/
theorem restart_power {q : ℕ} (hq : 2 ≤ q) {a c : ℝ} (ha : 0 < a) :
    (∀ g : ℕ → ℝ, (∀ k, ∀ n ≤ q ^ k,
        ∑ t ∈ range n, g (blockStart (q ^ ·) k + t) ≤ c * ((q : ℝ) ^ k) ^ a) →
      ∀ T : ℕ, 1 ≤ T → ∑ t ∈ range T, g t ≤ c * restartConstant a q * (T : ℝ) ^ a) ∧
    (0 ≤ c → (∀ k, ∀ n ≤ q ^ k, ∑ t ∈ range n, impulses (q ^ ·) (fun k => c * ((q : ℝ) ^ k) ^ a)
        (blockStart (q ^ ·) k + t) ≤ c * ((q : ℝ) ^ k) ^ a)) ∧
    Tendsto (fun K => (∑ t ∈ range (blockStart (q ^ ·) K + 1),
        impulses (q ^ ·) (fun k => c * ((q : ℝ) ^ k) ^ a) t) /
        ((blockStart (q ^ ·) K + 1 : ℕ) : ℝ) ^ a) atTop (𝓝 (c * restartConstant a q)) := by
  have hL : ∀ k, 0 < q ^ k := fun k => pow_pos (by omega) k
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqa : 1 < (q : ℝ) ^ a := Real.one_lt_rpow (by linarith) ha
  have hqa0 : (0 : ℝ) < (q : ℝ) ^ a - 1 := by linarith
  refine ⟨fun g hg T hT => ?_, fun hc k n hn => ?_, ?_⟩
  · -- the upper bound
    have hc : 0 ≤ c := by simpa using hg 0 0 (by simp)
    obtain ⟨K, hK1, hK2⟩ := exists_block hL hT
    refine (sum_le_sum_blocks _ g _ hg hK1.le hK2).trans ?_
    rw [sum_block_bounds q a c K hqa.ne']
    -- `q^K ≤ (q - 1) T`
    have hS := blockStart_pow hq K
    have hST : (blockStart (q ^ ·) K : ℝ) ≤ T - 1 := by
      have : blockStart (q ^ ·) K + 1 ≤ T := hK1
      have : ((blockStart (q ^ ·) K + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast this
      push_cast at this
      linarith
    have hqK : (q : ℝ) ^ K ≤ ((q : ℝ) - 1) * T := by
      rw [hS] at hST
      rw [div_le_iff₀ (by linarith)] at hST
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      nlinarith
    have hpow : ((q : ℝ) ^ a) ^ (K + 1) ≤ ((q : ℝ) * ((q : ℝ) - 1)) ^ a * (T : ℝ) ^ a := by
      rw [pow_succ, rpow_pow_comm hq0.le, mul_comm, Real.mul_rpow hq0.le (by linarith),
        mul_assoc, ← Real.mul_rpow (by linarith) (Nat.cast_nonneg T)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqK ha.le)
        (by positivity)
    rw [restartConstant]
    rw [div_le_iff₀ hqa0]
    have : c * (((q : ℝ) ^ a) ^ (K + 1) - 1) ≤ c * (((q : ℝ) * ((q : ℝ) - 1)) ^ a * (T : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    calc c * (((q : ℝ) ^ a) ^ (K + 1) - 1)
        ≤ c * (((q : ℝ) * ((q : ℝ) - 1)) ^ a * (T : ℝ) ^ a) := this
      _ = c * (((q : ℝ) * ((q : ℝ) - 1)) ^ a / ((q : ℝ) ^ a - 1)) * (T : ℝ) ^ a *
          ((q : ℝ) ^ a - 1) := by field_simp
  · exact impulses_block_le hL (fun k => mul_nonneg hc (by positivity)) k n hn
  · -- the limit along the first rounds of the blocks
    set A := c / ((q : ℝ) ^ a - 1) * ((q : ℝ) - 1) ^ a
    have hF : Tendsto (fun u : ℝ => A * (((q : ℝ) ^ a - u ^ (-a)) * (u / (u + (q - 2))) ^ a))
        atTop (𝓝 (A * (((q : ℝ) ^ a - 0) * 1 ^ a))) := by
      refine tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_rpow_neg_atTop ha)).mul ?_)
      refine Tendsto.rpow_const ?_ (Or.inl one_ne_zero)
      have h1 : Tendsto (fun u : ℝ => 1 / (1 + (q - 2) * u⁻¹)) atTop
          (𝓝 (1 / (1 + (q - 2) * 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by norm_num)
      simp only [mul_zero, add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with u hu
      field_simp
    have hlim : A * (((q : ℝ) ^ a - 0) * 1 ^ a) = c * restartConstant a q := by
      simp only [A, restartConstant, sub_zero, Real.one_rpow, mul_one]
      rw [Real.mul_rpow hq0.le (by linarith)]
      field_simp
    rw [hlim] at hF
    have hu : Tendsto (fun K : ℕ => ((q : ℝ) ^ K)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by linarith)
    refine (hF.comp hu).congr' ?_
    filter_upwards with K
    have hpos : (0 : ℝ) < (q : ℝ) ^ K := by positivity
    have hsum := sum_impulses_block hL (fun k => c * ((q : ℝ) ^ k) ^ a) (K := K)
      (T := blockStart (q ^ ·) K + 1) (Nat.lt_succ_self _)
      (by rw [show blockStart (q ^ ·) (K + 1) = blockStart (q ^ ·) K + q ^ K from
        sum_range_succ _ _]; have := hL K; omega)
    simp only [Function.comp]
    rw [hsum, sum_block_bounds q a c K hqa.ne']
    have hT : ((blockStart (q ^ ·) K + 1 : ℕ) : ℝ) = ((q : ℝ) ^ K + (q - 2)) / ((q : ℝ) - 1) := by
      have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
      push_cast
      rw [blockStart_pow hq K]
      field_simp
      ring
    rw [hT, Real.div_rpow hpos.le (by linarith)]
    rw [Real.div_rpow (by linarith : (0 : ℝ) ≤ (q : ℝ) ^ K + ((q : ℝ) - 2))
      (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1)]
    rw [Real.rpow_neg hpos.le]
    rw [pow_succ, rpow_pow_comm hq0.le]
    have h1 : 0 < ((q : ℝ) ^ K) ^ a := Real.rpow_pos_of_pos hpos a
    have h2 : 0 < ((q : ℝ) ^ K + (q - 2)) ^ a := Real.rpow_pos_of_pos (by linarith) a
    have h3 : 0 < ((q : ℝ) - 1) ^ a := Real.rpow_pos_of_pos (by linarith) a
    simp only [A]
    field_simp


-- The constant for square-root bounds in terms of `s = √q`: `C(1/2, q) = s √(s² - 1)/(s - 1)`, so
-- `C(1/2, q)² = s²(s + 1)/(s - 1)`.
private theorem restartConstant_half_sq {q : ℝ} (hq : 1 < q) :
    0 < restartConstant (1 / 2) q ∧
      restartConstant (1 / 2) q ^ 2 = √q ^ 2 * (√q + 1) / (√q - 1) := by
  have hs1 : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq
  have hsq : √q ^ 2 = q := Real.sq_sqrt (by linarith)
  have hC : restartConstant (1 / 2) q = √(q * (q - 1)) / (√q - 1) := by
    rw [restartConstant, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hpos : 0 < √(q * (q - 1)) := Real.sqrt_pos.2 (by nlinarith)
  refine ⟨by rw [hC]; exact div_pos hpos (by linarith), ?_⟩
  rw [hC, div_pow, Real.sq_sqrt (by nlinarith)]
  have hne : √q - 1 ≠ 0 := by linarith
  rw [div_eq_div_iff (by positivity) hne]
  generalize √q = s at hsq ⊢
  subst hsq
  ring

/-- **For square-root block bounds, the constant $C(1/2, q)$ of restarts on blocks of lengths $q^k$
is smallest at $q = \varphi^2$, where it equals $\varphi^2\sqrt\varphi$, and among the integers $q
\ge 2$ it is smallest at $q = 3$.** Let $\varphi = (1 + \sqrt5)/2$ and, for $q > 1$, $C(1/2, q) =
\sqrt{q(q - 1)}/(\sqrt q - 1)$. For every real $q > 1$:

1. $C(1/2, q) \ge \varphi^2\sqrt\varphi$;
2. $C(1/2, q) = \varphi^2\sqrt\varphi$ if and only if $q = \varphi^2$;
3. $C(1/2, 2) = 2 + \sqrt2$;
4. $C(1/2, 3) = (3\sqrt2 + \sqrt6)/2$;
5. $C(1/2, 3) \le C(1/2, n)$ for every integer $n \ge 2$.

Source: in substance, the best ratio $q = \varphi^2$ of the block lengths for square-root bounds,
with the constant $\varphi^2\sqrt\varphi$, is in L. Besson and E. Kaufmann, *What doubling tricks
can and can't do for multi-armed bandits*, preprint, arXiv:1803.06971, 2018, and
$C(1/2, 2) = 2 + \sqrt2 = \sqrt2/(\sqrt2 - 1)$ is the factor of the doubling trick with blocks
$2^k$, as in A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017
(authors' version of 13 December 2016, Exercise 18.5). Derived here: that $q = \varphi^2$ is the
only ratio with this constant, the value at $q = 3$ and the best integer, with the proof. -/
theorem restartConstant_half {q : ℝ} (hq : 1 < q) :
    φ ^ 2 * √φ ≤ restartConstant (1 / 2) q ∧
      (restartConstant (1 / 2) q = φ ^ 2 * √φ ↔ q = φ ^ 2) ∧
      restartConstant (1 / 2) 2 = 2 + √2 ∧ restartConstant (1 / 2) 3 = (3 * √2 + √6) / 2 ∧
      ∀ n : ℕ, 2 ≤ n → restartConstant (1 / 2) 3 ≤ restartConstant (1 / 2) n := by
  have hφ := goldenRatio_sq
  have hφ1 := one_lt_goldenRatio
  generalize φ = x at hφ hφ1 ⊢
  have h5 : x ^ 5 = 5 * x + 3 := by linear_combination (x ^ 3 + x ^ 2 + 2 * x + 3) * hφ
  have hG : (x ^ 2 * √x) ^ 2 = x ^ 5 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hGpos : 0 < x ^ 2 * √x := by positivity
  -- `C(1/2, q)² - x⁵ = (s - x)²(s + 2x + 1)/(s - 1)` with `s = √q`
  have key : ∀ {q : ℝ}, 1 < q → restartConstant (1 / 2) q ^ 2 - x ^ 5 =
      (√q - x) ^ 2 * (√q + 2 * x + 1) / (√q - 1) := by
    intro q hq
    have hs1 : 1 < √q := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq
    rw [(restartConstant_half_sq hq).2, h5]
    have hne : √q - 1 ≠ 0 := by linarith
    field_simp
    generalize √q = s at hne ⊢
    linear_combination (3 * s - 2 * x - 3) * hφ
  obtain ⟨hCpos, -⟩ := restartConstant_half_sq hq
  have hs1 : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq
  have hk := key hq
  have hnn : 0 ≤ (√q - x) ^ 2 * (√q + 2 * x + 1) / (√q - 1) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have hC2 : restartConstant (1 / 2) 2 = 2 + √2 := by
    rw [restartConstant, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (2 - 1) = 2 by norm_num, div_eq_iff (by linarith)]
    nlinarith
  have hC3 : restartConstant (1 / 2) 3 = (3 * √2 + √6) / 2 := by
    rw [restartConstant, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : √6 = √2 * √3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hs : (1 : ℝ) < √3 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (3 : ℝ) * (3 - 1) = 6 by norm_num, div_eq_iff (by linarith), h6]
    linear_combination (-√2 / 2) * h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the lower bound
    rw [← abs_of_pos hGpos, ← abs_of_pos hCpos]
    exact sq_le_sq.1 (by rw [hG]; linarith)
  · -- equality exactly at `q = x²`
    constructor
    · intro heq
      have h0 : (√q - x) ^ 2 * (√q + 2 * x + 1) / (√q - 1) = 0 := by rw [← hk, heq, hG]; ring
      rw [div_eq_zero_iff, mul_eq_zero] at h0
      have hs : √q = x := by
        rcases h0 with (h | h) | h
        · nlinarith [sq_nonneg (√q - x)]
        · linarith
        · linarith
      rw [← Real.sq_sqrt (show 0 ≤ q by linarith), hs]
    · intro hqx
      have hs : √q = x := by rw [hqx, Real.sqrt_sq (by linarith)]
      have h0 : restartConstant (1 / 2) q ^ 2 = (x ^ 2 * √x) ^ 2 := by
        rw [hG]; linarith [show (√q - x) ^ 2 * (√q + 2 * x + 1) / (√q - 1) = 0 by rw [hs]; simp]
      rw [← abs_of_pos hGpos, ← abs_of_pos hCpos]
      exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h0
  · exact hC2
  · exact hC3
  · -- `q = 3` is the best integer
    intro n hn
    have h3pos := (restartConstant_half_sq (show (1 : ℝ) < 3 by norm_num)).1
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · have : n = 2 := by omega
      subst this
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hC2, hC3]
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hp : 0 ≤ √2 * √6 := by positivity
      have h12 : (√2 * √6) ^ 2 = 12 := by rw [mul_pow, h2, h6]; norm_num
      have : √2 * √6 < 4 := by nlinarith
      have hs2 := Real.sqrt_nonneg 2
      have hs6 := Real.sqrt_nonneg 6
      have : √2 + √6 < 4 := by nlinarith
      linarith
    · have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      obtain ⟨hnpos, hnsq⟩ := restartConstant_half_sq (show (1 : ℝ) < n by linarith)
      obtain ⟨-, h3sq⟩ := restartConstant_half_sq (show (1 : ℝ) < 3 by norm_num)
      rw [← abs_of_pos h3pos, ← abs_of_pos hnpos]
      refine sq_le_sq.1 ?_
      rw [hnsq, h3sq]
      have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hts : √3 ≤ √(n : ℝ) := Real.sqrt_le_sqrt hn3'
      have ht1 : 1.7 < √3 := by
        rw [show (1.7 : ℝ) = √(1.7 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have ht2 : √3 < 1.75 := by
        rw [show (1.75 : ℝ) = √(1.75 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      generalize √(n : ℝ) = s at hts ⊢
      generalize √3 = t at ht hts ht1 ht2 ⊢
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hf : 0 ≤ s ^ 2 * t + s * t ^ 2 - s ^ 2 - t ^ 2 - s - t := by
        have h1 : 1 ≤ s * (t - 1) := by nlinarith
        have h2 : 1 ≤ t * (s - 1) := by nlinarith
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hts) hf]


-- The blocks of lengths `2^(k+1)` start at `2^(k+1) - 2`.
private theorem blockStart_two_pow_succ (k : ℕ) :
    blockStart (fun j => 2 ^ (j + 1)) k + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    rw [show blockStart (fun j => 2 ^ (j + 1)) (k + 1) =
      blockStart (fun j => 2 ^ (j + 1)) k + 2 ^ (k + 1) from sum_range_succ _ _]
    rw [pow_succ 2 (k + 1)]
    omega

-- The sum of the block bounds `c log 2^(k+1)` over the blocks `k ≤ K`.
private theorem sum_log_bounds (c : ℝ) (K : ℕ) :
    ∑ k ∈ range (K + 1), c * log (2 ^ (k + 1)) = c * log 2 * ((K + 1) * (K + 2) / 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Real.log_pow]
    push_cast
    ring

/-- **For blocks of lengths $2^{k+1}$ and block bounds $c\log L_k$, the sum over the first $T$
rounds is at most $c\log2\,(K + 1)(K + 2)/2$ when round $T - 1$ lies in block $K$; the impulses
reach this value, which for $c > 0$ is more than $(K + 1)/2$ times $c\log T$.** Let $c$ be a real
number, the blocks have lengths $L_k = 2^{k+1}$, so that block $k$ starts at $S_k = 2^{k+1} - 2$,
and $\log$ be the natural logarithm. For natural numbers $K$ and $T$ with $2^{K+1} < T + 2 \le
2^{K+2}$, that is $S_K < T \le S_{K+1}$:

1. for every real sequence $g$ with $\sum_{t < n} g(S_k + t) \le c\log 2^{k+1}$ for every block $k$
   and every $n \le 2^{k+1}$, $\sum_{t < T} g(t) \le c\log2\,(K + 1)(K + 2)/2$;
2. if $c \ge 0$, the sequence $g^*$ that is $c\log 2^{k+1}$ at round $S_k$ and $0$ elsewhere
   satisfies these block bounds;
3. $\sum_{t < T} g^*(t) = c\log2\,(K + 1)(K + 2)/2$;
4. if $c > 0$, then $c\,\frac{K + 1}{2}\log T < c\log2\,(K + 1)(K + 2)/2$.

Source: in substance L. Besson and E. Kaufmann, *What doubling tricks can and can't do for
multi-armed bandits*, preprint, arXiv:1803.06971, 2018, for the bound of order $(\log T)^2$ and for
the fact that blocks of geometric lengths cannot keep a bound of order $\log T$. Derived here: the
exact value, and items 2 to 4 for these block bounds, with their proofs. -/
theorem restart_log_geometric (c : ℝ) :
    (∀ g : ℕ → ℝ, (∀ k, ∀ n ≤ 2 ^ (k + 1),
        ∑ t ∈ range n, g (blockStart (fun j => 2 ^ (j + 1)) k + t) ≤ c * log (2 ^ (k + 1))) →
      ∀ K T : ℕ, 2 ^ (K + 1) < T + 2 → T + 2 ≤ 2 ^ (K + 2) →
        ∑ t ∈ range T, g t ≤ c * log 2 * ((K + 1) * (K + 2) / 2)) ∧
    (0 ≤ c → ∀ k, ∀ n ≤ 2 ^ (k + 1), ∑ t ∈ range n, impulses (fun j => 2 ^ (j + 1))
        (fun k => c * log (2 ^ (k + 1))) (blockStart (fun j => 2 ^ (j + 1)) k + t) ≤
          c * log (2 ^ (k + 1))) ∧
    ∀ K T : ℕ, 2 ^ (K + 1) < T + 2 → T + 2 ≤ 2 ^ (K + 2) →
      ∑ t ∈ range T, impulses (fun j => 2 ^ (j + 1)) (fun k => c * log (2 ^ (k + 1))) t =
        c * log 2 * ((K + 1) * (K + 2) / 2) ∧
      (0 < c → c * ((K + 1) / 2) * log T < c * log 2 * ((K + 1) * (K + 2) / 2)) := by
  have hL : ∀ k, 0 < 2 ^ (k + 1) := fun k => pow_pos (by norm_num) _
  have hblock : ∀ K T : ℕ, 2 ^ (K + 1) < T + 2 → T + 2 ≤ 2 ^ (K + 2) →
      blockStart (fun j => 2 ^ (j + 1)) K < T ∧ T ≤ blockStart (fun j => 2 ^ (j + 1)) (K + 1) := by
    intro K T h1 h2
    have e1 := blockStart_two_pow_succ K
    have e2 := blockStart_two_pow_succ (K + 1)
    rw [show K + 1 + 1 = K + 2 by ring] at e2
    constructor <;> omega
  refine ⟨fun g hg K T h1 h2 => ?_, fun hc k n hn => ?_, fun K T h1 h2 => ⟨?_, fun hc => ?_⟩⟩
  · obtain ⟨hK1, hK2⟩ := hblock K T h1 h2
    exact (sum_le_sum_blocks _ g _ hg hK1.le hK2).trans (sum_log_bounds c K).le
  · exact impulses_block_le hL (fun k => mul_nonneg hc (Real.log_nonneg (one_le_pow₀
      (by norm_num)))) k n hn
  · obtain ⟨hK1, hK2⟩ := hblock K T h1 h2
    rw [sum_impulses_block hL _ hK1 hK2, sum_log_bounds]
  · have hT : 0 < T := by
      have : 2 ≤ 2 ^ (K + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hTlt : (T : ℝ) < 2 ^ (K + 2) := by
      have : T < 2 ^ (K + 2) := by omega
      exact_mod_cast this
    have hlog : log T < (K + 2) * log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      refine Real.log_lt_log (by exact_mod_cast hT) ?_
      have : ((K : ℝ) + 2) = ((K + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
      exact hTlt
    have hK : (0 : ℝ) < K + 1 := by positivity
    have := mul_lt_mul_of_pos_left hlog (mul_pos hc hK)
    nlinarith

/-- **For blocks of lengths $2^{2^k}$, that is $2, 4, 16, 256, \dots$, and block bounds $c\log L_k$,
the sum over the first $T \ge 2$ rounds is at most $4c\log T$.** Let $c$ be a real number, $\log$
the natural logarithm, and $g$ a real sequence with $\sum_{t < n} g(S_k + t) \le c\log 2^{2^k}$ for
every block $k$ and every $n \le 2^{2^k}$, where $S_k = 2^{2^0} + \dots + 2^{2^{k-1}}$. Then for
every natural number $T \ge 2$, $\sum_{t < T} g(t) \le 4c\log T$: at most $4$ times the bound $c\log
T$ of the strategy tuned to $T$.

Source: in substance, the constant factor of restarts on blocks of doubly exponential lengths for
logarithmic bounds is in L. Besson and E. Kaufmann, *What doubling tricks can and can't do for
multi-armed bandits*, preprint, arXiv:1803.06971, 2018. Derived here: this form, with its proof. -/
theorem restart_log_doubleExp {c : ℝ} (g : ℕ → ℝ)
    (hg : ∀ k, ∀ n ≤ 2 ^ 2 ^ k,
      ∑ t ∈ range n, g (blockStart (fun j => 2 ^ 2 ^ j) k + t) ≤ c * log (2 ^ 2 ^ k))
    {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ range T, g t ≤ 4 * c * log T := by
  have hL : ∀ k, 0 < 2 ^ 2 ^ k := fun k => pow_pos (by norm_num) _
  have hc : 0 ≤ c := by
    have h := hg 0 0 (by simp)
    simp only [range_zero, sum_empty, pow_zero, pow_one] at h
    exact (mul_nonneg_iff_of_pos_right (Real.log_pos one_lt_two)).1 h
  obtain ⟨K, hK1, hK2⟩ := exists_block hL (show 1 ≤ T by omega)
  refine (sum_le_sum_blocks _ g _ hg hK1.le hK2).trans ?_
  have hsum : ∑ k ∈ range (K + 1), c * log (2 ^ 2 ^ k) = c * log 2 * (2 ^ (K + 1) - 1) := by
    simp only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_sum, show (fun k => (2 : ℝ) ^ k * log 2) = fun k => log 2 * 2 ^ k from
      funext fun k => mul_comm _ _, ← mul_sum, geom_sum_eq (by norm_num)]
    ring
  rw [hsum]
  have hT2 : log 2 ≤ log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · norm_num
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    -- block `m` lies before `T`, so `T > 2^(2^m)`
    have hbig : 2 ^ 2 ^ m ≤ blockStart (fun j => 2 ^ 2 ^ j) (m + 1) := by
      rw [show blockStart (fun j => 2 ^ 2 ^ j) (m + 1) =
        blockStart (fun j => 2 ^ 2 ^ j) m + 2 ^ 2 ^ m from sum_range_succ _ _]
      omega
    have hTm : ((2 ^ 2 ^ m : ℕ) : ℝ) < T := by exact_mod_cast (lt_of_le_of_lt hbig hK1)
    have hlog : (2 : ℝ) ^ m * log 2 < log T := by
      rw [show (2 : ℝ) ^ m * log 2 = ((2 ^ m : ℕ) : ℝ) * log 2 by push_cast; ring,
        ← Real.log_pow]
      refine Real.log_lt_log (by positivity) ?_
      exact_mod_cast hTm
    have hpow : (2 : ℝ) ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
    rw [hpow]
    nlinarith

open OnlineConvexLowerBound in
/-- **Constant-step update on an interval against signs.** Let $D$, $G$ and $\eta$ be real numbers.
Against signs $s_0, s_1, \dots \in \{-1, +1\}$, where the value true stands for $+1$, the play at
round $t$ is $x_t$, with $x_0 = 0$ and $x_{i+1} = \max(-D/2, \min(D/2, x_i - \eta s_i G))$; it
depends only on the first $t$ signs. The loss of round $t$ is $s_t G x_t$. For $D, G, \eta \ge 0$
this is projected online gradient descent on $[-D/2, D/2]$ from $0$.

Source: online gradient descent of M. Zinkevich, *Online convex programming and generalized
infinitesimal gradient ascent*, Proceedings of the 20th International Conference on Machine Learning
(ICML), 2003, with a constant step on an interval; written here as a definition. -/
noncomputable def ogdAlg (D G η : ℝ) : ∀ t : ℕ, (Fin t → Bool) → ℝ := fun t s =>
  ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
    (fun i _ => if h : i < t then BooleanCube.cubeVal (s ⟨i, h⟩) * G else 0) η 0 t

/-- **The block of a round.** For block lengths $L_0, L_1, \dots$ with block starts $S_k = L_0 +
\dots + L_{k-1}$ and a round $t$, the largest $k \le t$ with $S_k \le t$. When every length is
positive, it is the $k$ with $S_k \le t < S_{k+1}$.

Source: introduced here as notation. -/
def blockIndex (L : ℕ → ℕ) (t : ℕ) : ℕ := Nat.findGreatest (fun k => blockStart L k ≤ t) t

/-- **An algorithm restarted at the first round of every block.** Let $L_0, L_1, \dots$ be block
lengths with block starts $S_k = L_0 + \dots + L_{k-1}$, and $A_0, A_1, \dots$ algorithms, each
mapping a round $t$ and the first $t$ signs to a play. At a round $t$, with $k$ the largest $k \le
t$ with $S_k \le t$, which is the block of $t$ when every length is positive, the restarted
algorithm plays what $A_k$ plays at round $t - S_k$ on the signs of block $k$ seen so far, $s_{S_k},
\dots, s_{t-1}$.

Source: the restarts of the doubling trick of N. Cesa-Bianchi, Y. Freund, D. Haussler, D. P.
Helmbold, R. E. Schapire and M. K. Warmuth, *How to use expert advice*, Journal of the ACM 44
(1997), 427–485; written here as a definition. -/
noncomputable def restarted (L : ℕ → ℕ) (A : ℕ → ∀ t : ℕ, (Fin t → Bool) → ℝ) :
    ∀ t : ℕ, (Fin t → Bool) → ℝ := fun t s =>
  A (blockIndex L t) (t - blockStart L (blockIndex L t)) fun i =>
    if h : blockStart L (blockIndex L t) + i.val < t then s ⟨_, h⟩ else true


-- With positive block lengths, a round `t` of block `k` has block index `k`.
private theorem blockIndex_eq {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {k t : ℕ}
    (h1 : blockStart L k ≤ t) (h2 : t < blockStart L (k + 1)) : blockIndex L t = k := by
  rw [blockIndex, Nat.findGreatest_eq_iff]
  refine ⟨(le_blockStart hL k).trans h1, fun _ => h1, fun n hn _ hP => ?_⟩
  have : blockStart L (k + 1) ≤ blockStart L n := (blockStart_strictMono hL).monotone hn
  omega

open OnlineConvexLowerBound in
-- The regret on the all-plus signs, for `D = 2` and `G = 1`, is the sum of `x_t + 1`.
private theorem regret_allPlus (A : ∀ t : ℕ, (Fin t → Bool) → ℝ) (n : ℕ) :
    regret n A 2 1 (fun _ => true) = ∑ t ∈ range n, (A t (fun _ => true) + 1) := by
  simp only [regret, playAt, BooleanCube.cubeVal_true, one_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun t => A t fun _ => true) n, sum_add_distrib]
  simp

open OnlineConvexLowerBound in
-- On the all-plus signs, OGD with step `η ≥ 0` on `[-1, 1]` from `0` plays `x_t` with
-- `x_t + 1 = max(0, 1 - tη)`; this follows from item 1 of `ogd_constant_step_regret`.
private theorem ogdAlg_allPlus {η : ℝ} (hη : 0 ≤ η) (t : ℕ) :
    ogdAlg 2 1 η t (fun _ => true) + 1 = max 0 (1 - t * η) := by
  have h : ∀ n, ∑ s ∈ range n, (ogdAlg 2 1 η s (fun _ => true) + 1) =
      ∑ s ∈ range n, max 0 (1 - s * η) := by
    intro n
    rw [← regret_allPlus]
    have := (ogd_constant_step_regret (D := 2) (G := 1) (η := η) (by norm_num) (by norm_num)
      hη n).1
    refine (this : regret n (ogdAlg 2 1 η) 2 1 _ = _).trans ?_
    norm_num
  have h1 := h (t + 1)
  rw [sum_range_succ, sum_range_succ, h t] at h1
  linarith

-- One run of OGD with step `2^{-k}` on at least `2^k` all-plus rounds has regret `(2^k + 1)/2`.
private theorem sum_max_block (k n : ℕ) (hn : 2 ^ k ≤ n) :
    ∑ j ∈ range n, max 0 (1 - j * (1 / 2 : ℝ) ^ k) = (2 ^ k + 1) / 2 := by
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [← sum_range_add_sum_Ico _ hn]
  have hzero : ∑ j ∈ Ico (2 ^ k) n, max 0 (1 - j * (1 / 2 : ℝ) ^ k) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' : ((2 ^ k : ℕ) : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
    push_cast at hj'
    refine max_eq_left ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, sub_nonpos, le_div_iff₀ hpos]
    linarith
  rw [hzero, add_zero]
  have hterm : ∀ j ∈ range (2 ^ k), max 0 (1 - j * (1 / 2 : ℝ) ^ k) =
      1 - j * (1 / 2 : ℝ) ^ k := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ 2 ^ k := by
      have : j + 1 ≤ 2 ^ k := mem_range.1 hj
      exact_mod_cast this
    refine max_eq_right ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, sub_nonneg, div_le_iff₀ hpos]
    linarith
  have hsum : ∑ j ∈ range (2 ^ k), (j : ℝ) = 2 ^ k * (2 ^ k - 1) / 2 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two (2 ^ k))
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := k))] at h
    linarith
  rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_mul, hsum]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

-- On the all-plus signs, the restarted algorithm plays what the run of the current block plays on
-- the all-plus signs.
private theorem restarted_allPlus (L : ℕ → ℕ) (A : ℕ → ∀ t : ℕ, (Fin t → Bool) → ℝ) (t : ℕ) :
    restarted L A t (fun _ => true) =
      A (blockIndex L t) (t - blockStart L (blockIndex L t)) (fun _ => true) := by
  simp only [restarted, dite_eq_ite, ite_self]

-- `∑_{k<K} (2^k + 1)/2 = (2^K - 1 + K)/2`.
private theorem sum_half_pow (K : ℕ) :
    ∑ k ∈ range K, ((2 : ℝ) ^ k + 1) / 2 = (2 ^ K - 1 + K) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

-- The blocks of lengths `4^k` start at `S_k` with `3 S_k + 1 = 4^k`.
private theorem blockStart_four_pow (k : ℕ) : blockStart (4 ^ ·) k * 3 + 1 = 4 ^ k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    rw [show blockStart (4 ^ ·) (k + 1) = blockStart (4 ^ ·) k + 4 ^ k from sum_range_succ _ _,
      pow_succ]
    omega

open OnlineConvexLowerBound in
/-- **On the signs that are all $+1$, online gradient descent on $[-1, 1]$ restarted on blocks of
lengths $4^k$ with steps $2^{-k}$ has regret $(2^{K+1} + K)/2$ at $T = 4^K$, while the step
$2^{-K} = 1/\sqrt T$ has regret $(2^K + 1)/2$; the ratio of the two tends to $2$.** Let the player
choose $x_t \in [-1, 1]$, lose $s_t x_t$ at round $t$ for signs $s_t = +1$, and have as regret over
$T$ rounds its total loss minus that of the best fixed point of $[-1, 1]$. Let the restarted learner
run, in block $k$ of length $4^k$, online gradient descent from $0$ with step $2^{-k}$ on the signs
of that block. For every natural number $K$:

1. the regret of the restarted learner over the first $4^K$ rounds is $(2^{K+1} + K)/2$;
2. the regret of online gradient descent from $0$ with step $2^{-K}$ over the first $4^K$ rounds is
   $(2^K + 1)/2$;
3. $(2^{K+1} + K)/(2^K + 1)$ tends to $2$ as $K \to \infty$.

Source: online gradient descent of M. Zinkevich, *Online convex programming and generalized
infinitesimal gradient ascent*, Proceedings of the 20th International Conference on Machine Learning
(ICML), 2003. Item 2 is a case of the exact regret of a constant step against equal signs. Derived
here: items 1 and 3, with their proofs. -/
theorem ogd_restarts (K : ℕ) :
    regret (4 ^ K) (restarted (4 ^ ·) fun k => ogdAlg 2 1 ((1 / 2) ^ k)) 2 1 (fun _ => true) =
        (2 ^ (K + 1) + K) / 2 ∧
      regret (4 ^ K) (ogdAlg 2 1 ((1 / 2) ^ K)) 2 1 (fun _ => true) = (2 ^ K + 1) / 2 ∧
      Tendsto (fun K : ℕ => ((2 : ℝ) ^ (K + 1) + K) / (2 ^ K + 1)) atTop (𝓝 2) := by
  have hL : ∀ k, 0 < 4 ^ k := fun k => pow_pos (by norm_num) k
  have hη : ∀ k, (0 : ℝ) ≤ (1 / 2) ^ k := fun k => by positivity
  have h4 : 2 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
  refine ⟨?_, ?_, ?_⟩
  · rw [regret_allPlus]
    -- the plays of the restarted algorithm, round by round
    have hplay : ∀ k j, j < 4 ^ k →
        restarted (4 ^ ·) (fun k => ogdAlg 2 1 ((1 / 2) ^ k)) (blockStart (4 ^ ·) k + j)
          (fun _ => true) + 1 = max 0 (1 - j * (1 / 2 : ℝ) ^ k) := by
      intro k j hj
      have hS : blockStart (4 ^ ·) (k + 1) = blockStart (4 ^ ·) k + 4 ^ k := sum_range_succ _ _
      have hk : blockIndex (4 ^ ·) (blockStart (4 ^ ·) k + j) = k :=
        blockIndex_eq (L := (4 ^ ·)) hL (by omega) (by omega)
      rw [restarted_allPlus, hk, Nat.add_sub_cancel_left]
      exact ogdAlg_allPlus (hη k) j
    -- split the first `4^K` rounds into the blocks `k < K` and the start of block `K`
    have hSK := blockStart_four_pow K
    obtain ⟨n, hn⟩ : ∃ n, 4 ^ K = blockStart (4 ^ ·) K + n :=
      ⟨4 ^ K - blockStart (4 ^ ·) K, by omega⟩
    have hn1 : 2 ^ K ≤ n := by
      have h2 : (2 : ℕ) ^ K * 2 ^ K = 4 ^ K := by rw [← mul_pow]; norm_num
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      nlinarith
    have hn2 : n ≤ 4 ^ K := by omega
    rw [hn, sum_range_add, sum_range_blockStart]
    rw [sum_congr rfl fun k _ => sum_congr rfl fun j hj => hplay k j (mem_range.1 hj)]
    rw [sum_congr rfl fun j hj => hplay K j (by have := mem_range.1 hj; omega)]
    rw [sum_congr rfl fun k _ => sum_max_block k (4 ^ k) (Nat.pow_le_pow_left (by norm_num) k),
      sum_max_block K n hn1]
    -- `∑_{k ≤ K} (2^k + 1)/2 = (2^{K+1} + K)/2`
    rw [sum_half_pow K]
    ring
  · rw [regret_allPlus]
    rw [sum_congr rfl fun t _ => ogdAlg_allPlus (hη K) t]
    exact sum_max_block K (4 ^ K) h4
  · -- the ratio `(2^{K+1} + K)/(2^K + 1) = 2 + (K/2^K - 2/2^K) · 2^K/(2^K + 1)` tends to `2`
    have h1 : Tendsto (fun K : ℕ => (K : ℝ) ^ 1 / 2 ^ K) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have h2 : Tendsto (fun K : ℕ => (2 : ℝ) / 2 ^ K) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 2
      simpa [div_eq_mul_inv] using this
    have h3 : Tendsto (fun K : ℕ => (2 : ℝ) ^ K / (2 ^ K + 1)) atTop (𝓝 1) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num))
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add this) (by norm_num)
      simp only [add_zero, div_one] at h
      refine h.congr' (Eventually.of_forall fun K => ?_)
      have : (0 : ℝ) < 2 ^ K := by positivity
      simp only [Pi.div_apply, one_div, inv_pow]
      field_simp
    have h := (tendsto_const_nhds (x := (2 : ℝ))).add ((h1.sub h2).mul h3)
    simp only [sub_zero, zero_mul, add_zero] at h
    refine h.congr' (Eventually.of_forall fun K => ?_)
    have : (0 : ℝ) < 2 ^ K := by positivity
    simp only [pow_one]
    field_simp
    ring

end Cslib.MachineLearning.RestartSchedules
