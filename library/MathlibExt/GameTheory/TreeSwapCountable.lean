/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.TreeSwap
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TreeSwap over a countable set of actions

TreeSwap, the construction of Dagan, Daskalakis, Fishelson and Golowich that turns a learner with
small external regret into one with small swap regret, here for actions forming any set $X$. A
probability distribution on $X$ is given by masses summing to $1$, which are positive at no more
than countably many actions, and possibly at infinitely many. The learner plays distributions and
receives utilities $f : X \to [0, 1]$ from a class $F$ closed under convex combinations; the
utility of a distribution $x$ is the expectation $f(x) = \sum_s x[s] f[s]$. For integers
$M \ge 2$ and $d \ge 1$, TreeSwap runs a copy of a learner for $M$ rounds at every internal node of
the $M$-ary tree of depth $d$ (the nodes of depths $0$ to $d - 1$), and plays in each round the
uniform mixture of the distributions of the $d$ internal nodes on the path from the root to the
round's leaf. If the learner's normalized external regret over $M$ rounds is at most $R$ for every
sequence of utilities in $F$, TreeSwap's normalized swap regret over $T$ rounds, with
$M^{d-1} \le T \le M^d$, is at most $R + 3/d$.

## Main definitions and statements

* The utility of a distribution, and the normalized external and swap regrets of a sequence of
  distributions and utilities, as suprema over the actions and over all maps $X \to X$.
* TreeSwap, for a deterministic learner given by its distribution after each history of
  utilities, as the uniform mixture of its $d$ levels.
* The swap-regret bound $R + 3/d$ with the source's hypotheses: a countable set of actions, a
  learner for every horizon, and $M^{d-1} \le T \le M^d$. It holds for every sequence of utilities
  in $F$, and so against every adaptive adversary.
* The same bound in the generality the proof gives, from which the first follows: any set of
  actions, one learner for $M$ rounds, and every $T \ge M^{d-1}$.

## Implementation notes

The construction reuses the block indices and the feedback of the finite-action TreeSwap: the
learner at depth $k + 1$ receives the averages of the completed blocks of $M^{d-k-1}$ rounds since
its node began. The proof compares two adjacent levels at a time: on a block of the shallower level,
its swapped utility is a convex combination of the utilities of fixed actions over that block, which
the learner of the deeper level's node, run on the averages of the block's $M$ sub-blocks, matches
up to $R$ per round. Three points of the argument are made explicit:

* The learner's guarantee bounds a supremum over the actions, and the proof uses it at every fixed
  action; it assumes no action attaining that supremum, which need not exist when there are
  infinitely many actions.
* A level's last block is cut at the horizon: the comparison runs over the level's completed blocks,
  and each round from the start of the unfinished block to the horizon $T$ adds at most $1$, so at
  most one block length in all.
* The sum telescopes over all $d - 1$ pairs of adjacent levels, the pair of the two deepest levels
  included; what remains is the deepest level's swapped utility, at most $T$, minus the root
  level's utility, at least $0$.

No utility outside $F$ is fed to a learner.

## References

* [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0: an
  efficient reduction for large action spaces*][dagan2023swap]
-/

@[expose] public section

namespace MathlibExt.GameTheory.CountableRegret

open scoped BigOperators ENNReal
open Finset

variable {X : Type*}

/-- **Utility of a distribution.** Fix a set $X$, a function $g : X \to \mathbb{R}$ and a
probability distribution $x$ on $X$, given by masses $x[s] \ge 0$ with $\sum_{s \in X} x[s] = 1$;
such masses are positive at no more than countably many actions. The utility of $x$ is the
expectation $g(x) = \sum_{s \in X} x[s]\, g[s]$, a convergent series when $g$ is bounded; for a
series that is not summable the value is $0$ by convention.

Source: [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0:
an efficient reduction for large action spaces* (Section 2.1, pp. 9–10)][dagan2023swap], for a
countable set of actions with the discrete σ-algebra and utilities in $[0, 1]$; here $X$ is any
set, a distribution has at most countably many actions of positive mass, and $g$ is any real
function. -/
noncomputable def utility (g : X → ℝ) (x : PMF X) : ℝ := ∑' s, (x s).toReal * g s

/-- **Normalized external regret.** Fix a set $X$, $T \ge 0$, $x^{(1)}, \dots, x^{(T)}$
probability distributions on $X$ and $f^{(1)}, \dots, f^{(T)} : X \to \mathbb{R}$. The normalized
external regret is
$$\sup_{s^\star \in X} \frac1T \sum_{t=1}^T \big(f^{(t)}[s^\star] - f^{(t)}(x^{(t)})\big),$$
where $f(x)$ is the utility of $x$; the supremum of a set of reals that is empty or unbounded
above is $0$ by convention, and so is a quotient by $T = 0$.

Source: [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0:
an efficient reduction for large action spaces* (Definition 2.1, p. 10)][dagan2023swap], for a
countable set of actions and utilities in $[0, 1]$, for which the supremum is finite. -/
noncomputable def externalRegret {T : ℕ} (x : Fin T → PMF X) (f : Fin T → X → ℝ) : ℝ :=
  ⨆ s : X, (∑ t, (f t s - utility (f t) (x t))) / T

/-- **Normalized swap regret.** Fix a set $X$, $T \ge 0$, $x^{(1)}, \dots, x^{(T)}$
probability distributions on $X$ and $f^{(1)}, \dots, f^{(T)} : X \to \mathbb{R}$. The normalized
swap regret is
$$\sup_{\pi : X \to X} \frac1T \sum_{i \in X} \sum_{t=1}^T x^{(t)}[i]\,
\big(f^{(t)}[\pi(i)] - f^{(t)}[i]\big),$$
the supremum over all maps $\pi : X \to X$, where a series over $i$ that is not summable has the
value $0$, and so do the supremum of a set that is unbounded above and a quotient by $T = 0$.

Source: [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0:
an efficient reduction for large action spaces* (Definition 2.2, p. 10)][dagan2023swap], for a
countable set of actions and utilities in $[0, 1]$, for which the series converge and the supremum
is finite. -/
noncomputable def swapRegret {T : ℕ} (x : Fin T → PMF X) (f : Fin T → X → ℝ) : ℝ :=
  ⨆ π : X → X, (∑' i, ∑ t, (x t i).toReal * (f t (π i) - f t i)) / T

/-- **TreeSwap on an arbitrary action set.** Fix a set $X$ and a deterministic learner $A$, which
plays the probability distribution $A(h)$ on $X$ after each finite list $h$ of utilities
$X \to \mathbb{R}$, and integers $M \ge 2$ and $d \ge 1$. After a history $f_0, \dots, f_{n-1}$ of
utilities, TreeSwap plays the uniform mixture $\frac1d \sum_{k=0}^{d-1} A(h_k)$ of $d$ levels. Level
$k$ has blocks of $b_k = M^{d-k-1}$ rounds and its node begins anew every $M b_k$ rounds; its list
$h_k$ consists of the averages $\frac1{b_k} \sum_{i=0}^{b_k-1} f_{s+i}$ over the blocks completed
since its node began, that is, for $s = \lfloor n / (M b_k) \rfloor M b_k + j\, b_k$ with
$0 \le j < \lfloor n / b_k \rfloor \bmod M$. For $n < M^d$ the node of level $k$ is the internal
node of the $M$-ary tree of depth $d$ indexed by the first $k$ base-$M$ digits of $n$. The formulas
also define a distribution for $M \le 1$, where they have no tree meaning: for $M = 1$ every list
$h_k$ is empty, and for $M = 0$ the deepest level receives the whole history and the other levels
receive the empty list.

Source: [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0:
an efficient reduction for large action spaces* (Section 3, Algorithm 1, p. 13)][dagan2023swap],
for a countable set of actions and utilities in $[0, 1]$, which runs an instance of the learner with
horizon $M$ at each node, updated with the average utility of each block as it ends; here $X$ is any
set, the instances are the same deterministic learner run on their nodes' histories, and rounds
beyond $M^d$, outside the range of the source's theorem, begin the levels anew. -/
noncomputable def treeSwap (A : List (X → ℝ) → PMF X) (M d : ℕ) (hd : 1 ≤ d)
    (history : List (X → ℝ)) : PMF X :=
  (PMF.ofFintype (fun _ : Fin d => (d : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : d ≠ 0))
      (ENNReal.natCast_ne_top d))).bind fun k => A (Regret.treeSwapFeedback M d k history)

/-! ### Utilities of distributions -/

private theorem summable_toReal (x : PMF X) : Summable fun s => (x s).toReal :=
  ENNReal.summable_toReal x.tsum_coe_ne_top

private theorem tsum_toReal (x : PMF X) : ∑' s, (x s).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq x.apply_ne_top, x.tsum_coe, ENNReal.toReal_one]

private theorem summable_mul {g : X → ℝ} {B : ℝ} (hg : ∀ a, |g a| ≤ B) (x : PMF X) :
    Summable fun s => (x s).toReal * g s :=
  ((summable_toReal x).mul_right B).of_norm_bounded fun s => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg s) ENNReal.toReal_nonneg

private theorem utility_const (x : PMF X) (c : ℝ) : utility (fun _ => c) x = c := by
  unfold utility
  rw [tsum_mul_right, tsum_toReal, one_mul]

private theorem utility_le_utility {g g' : X → ℝ} {B B' : ℝ} (hg : ∀ a, |g a| ≤ B)
    (hg' : ∀ a, |g' a| ≤ B') (h : ∀ a, g a ≤ g' a) (x : PMF X) :
    utility g x ≤ utility g' x :=
  (summable_mul hg x).tsum_le_tsum
    (fun a => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg) (summable_mul hg' x)

private theorem utility_le_of_le {g : X → ℝ} {B c : ℝ} (hg : ∀ a, |g a| ≤ B) (h : ∀ a, g a ≤ c)
    (x : PMF X) : utility g x ≤ c := by
  have := utility_le_utility hg (fun _ => le_refl |c|) h x
  rwa [utility_const] at this

private theorem le_utility_of_le {g : X → ℝ} {B c : ℝ} (hg : ∀ a, |g a| ≤ B) (h : ∀ a, c ≤ g a)
    (x : PMF X) : c ≤ utility g x := by
  have := utility_le_utility (fun _ => le_refl |c|) hg h x
  rwa [utility_const] at this

private theorem utility_finsetSum {ι : Type*} (s : Finset ι) (g : ι → X → ℝ) {B : ℝ}
    (hg : ∀ i ∈ s, ∀ a, |g i a| ≤ B) (x : PMF X) :
    utility (fun a => ∑ i ∈ s, g i a) x = ∑ i ∈ s, utility (g i) x := by
  unfold utility
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i hi => summable_mul (hg i hi) x

private theorem utility_mul_left (c : ℝ) (g : X → ℝ) (x : PMF X) :
    utility (fun a => c * g a) x = c * utility g x := by
  unfold utility
  simp_rw [mul_left_comm _ c]
  exact tsum_mul_left

private theorem abs_le_one {g : X → ℝ} (h : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1) (a : X) : |g a| ≤ 1 :=
  abs_le.2 ⟨by linarith [(h a).1], (h a).2⟩

-- The mass of TreeSwap's distribution at an action, as the average of the levels' masses.
private theorem treeSwap_apply_toReal (A : List (X → ℝ) → PMF X) (M d : ℕ) (hd : 1 ≤ d)
    (history : List (X → ℝ)) (a : X) :
    (treeSwap A M d hd history a).toReal =
      ∑ k : Fin d, (d : ℝ)⁻¹ * (A (Regret.treeSwapFeedback M d k history) a).toReal := by
  unfold treeSwap
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun k _ =>
    ENNReal.mul_ne_top (by simp [PMF.ofFintype_apply]; omega) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_mul]
  simp [PMF.ofFintype_apply, ENNReal.toReal_inv]

private theorem utility_treeSwap (A : List (X → ℝ) → PMF X) (M d : ℕ) (hd : 1 ≤ d)
    (history : List (X → ℝ)) {g : X → ℝ} {B : ℝ} (hg : ∀ a, |g a| ≤ B) :
    utility g (treeSwap A M d hd history) =
      (∑ k : Fin d, utility g (A (Regret.treeSwapFeedback M d k history))) / d := by
  unfold utility
  simp_rw [treeSwap_apply_toReal, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun k _ => ?_, Finset.sum_div]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_assoc]
    rw [tsum_mul_left, inv_mul_eq_div]
  · simp_rw [mul_assoc]
    exact (summable_mul hg _).mul_left _

/-! ### Regret bounds of the learner -/

-- The external guarantee at a fixed action: the cumulative regret to `s` is at most `n R`.
private theorem sum_sub_utility_le {n : ℕ} (hn : 0 < n) {g : Fin n → X → ℝ}
    (hg : ∀ j a, g j a ∈ Set.Icc (0 : ℝ) 1) (q : Fin n → PMF X) {R : ℝ}
    (h : externalRegret q g ≤ R) (s : X) : ∑ j, (g j s - utility (g j) (q j)) ≤ n * R := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbdd : BddAbove (Set.range fun s => (∑ j, (g j s - utility (g j) (q j))) / n) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine div_le_one_of_le₀ ?_ hn'.le
    calc ∑ j, (g j s - utility (g j) (q j)) ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            linarith [(hg j s).2, le_utility_of_le (abs_le_one (hg j)) (fun a => (hg j a).1) (q j)]
      _ = n := by simp
  have := (le_ciSup hbdd s).trans h
  rwa [div_le_iff₀ hn', mul_comm] at this

-- The bound `R` of an external guarantee on a nonempty class is nonnegative: run the learner on a
-- constant sequence of an element of the class.
private theorem nonneg_of_guarantee {F : Set (X → ℝ)}
    (hF01 : ∀ g ∈ F, ∀ s, g s ∈ Set.Icc (0 : ℝ) 1) (A : List (X → ℝ) → PMF X) {M : ℕ} {R : ℝ}
    (hA : ∀ g : Fin M → X → ℝ, (∀ j, g j ∈ F) →
      externalRegret (fun j : Fin M => A ((List.ofFn g).take j)) g ≤ R)
    (hM : 0 < M) {g0 : X → ℝ} (hg0 : g0 ∈ F) : 0 ≤ R := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let q : Fin M → PMF X := fun j => A ((List.ofFn fun _ : Fin M => g0).take j)
  let C : ℝ := ∑ j, utility g0 (q j)
  have h1 : ∀ s, (M : ℝ) * g0 s - C ≤ M * R := fun s => by
    have := sum_sub_utility_le hM (g := fun _ => g0) (fun _ a => hF01 _ hg0 a) q
      (hA _ fun _ => hg0) s
    simpa [Finset.sum_sub_distrib, C] using this
  have h2 : ∀ j, utility g0 (q j) ≤ (C + M * R) / M := fun j =>
    utility_le_of_le (abs_le_one (hF01 _ hg0)) (fun s => by
      rw [le_div_iff₀ hM']
      linarith [h1 s]) (q j)
  have h3 : C ≤ M * ((C + M * R) / M) := by
    calc C ≤ ∑ _j : Fin M, (C + M * R) / M := Finset.sum_le_sum fun j _ => h2 j
      _ = M * ((C + M * R) / M) := by simp
  rw [mul_div_cancel₀ _ hM'.ne'] at h3
  nlinarith

/-! ### Arithmetic of the blocks -/

-- A round of a completed block of a node's window comes before round `t`.
private theorem lt_of_lt_digit {t b M j i : ℕ} (hj : j < t / b % M) (hi : i < b) :
    t / (b * M) * (b * M) + j * b + i < t := by
  have h1 := Nat.div_add_mod' t (b * M)
  have h2 : t % (b * M) = t % b + b * (t / b % M) := Nat.mod_mul
  have h3 : (j + 1) * b ≤ t / b % M * b := Nat.mul_le_mul_right _ hj
  nlinarith [Nat.zero_le (t % b)]

-- A round in the block `c` of size `b` has quotient `c`.
private theorem add_div_of_lt {c b i : ℕ} (hi : i < b) : (c * b + i) / b = c :=
  Nat.div_eq_of_lt_le (by omega) (by nlinarith)

-- Regrouping a sum over `N * b` rounds into `N` blocks of `b` rounds.
private theorem sum_range_mul_eq (φ : ℕ → ℝ) (b : ℕ) :
    ∀ N : ℕ, ∑ t ∈ range (N * b), φ t = ∑ c ∈ range N, ∑ i ∈ range b, φ (c * b + i)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, ← sum_range_mul_eq φ b N, add_mul, one_mul,
      Finset.sum_range_add]

-- The block sizes of all levels but the deepest sum to at most twice the largest.
private theorem sum_pow_le {M : ℕ} (hM : 2 ≤ M) : ∀ n : ℕ, ∑ k ∈ range n, M ^ (k + 1) ≤ 2 * M ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ M n]
    have ih := sum_pow_le hM n
    have : 2 * M ^ n ≤ M ^ n * M := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hM
    linarith

private theorem sum_pow_sub_le {M : ℕ} (hM : 2 ≤ M) (n : ℕ) :
    ∑ k : Fin n, M ^ (n - k) ≤ 2 * M ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => M ^ (n - k)) n]
  have hrefl : ∑ k ∈ range n, M ^ (n - k) = ∑ k ∈ range n, M ^ (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => M ^ (k + 1)) n]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    congr 1
    omega
  rw [hrefl]
  exact sum_pow_le hM n

-- The average of the `b` utilities from round `s` on.
private noncomputable def blockAvg (ℓ : ℕ → X → ℝ) (b s : ℕ) : X → ℝ :=
  fun a => (∑ i : Fin b, ℓ (s + i) a) / (b : ℝ)

-- The average of `b ≥ 1` elements of a convex class is in the class.
private theorem blockAvg_mem {F : Set (X → ℝ)} (hF : Convex ℝ F) {ℓ : ℕ → X → ℝ}
    (hℓ : ∀ t, ℓ t ∈ F) {b : ℕ} (hb : 0 < b) (s : ℕ) : blockAvg ℓ b s ∈ F := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : blockAvg ℓ b s = ∑ i : Fin b, (1 / (b : ℝ)) • ℓ (s + i) := by
    funext a
    simp only [blockAvg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    field_simp
  rw [h]
  refine hF.sum_mem (fun i _ => by positivity) ?_ (fun i _ => hℓ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- The feedback of a level, when the history agrees with `ℓ`.
private theorem treeSwapFeedback_eq_take {M : ℕ} (hM : 0 < M) (d : ℕ) (k : Fin d)
    (history : List (X → ℝ)) (ℓ : ℕ → X → ℝ)
    (hℓ : ∀ i < history.length, history.getD i 0 = ℓ i) :
    Regret.treeSwapFeedback M d k history =
      (List.ofFn fun j : Fin M => blockAvg ℓ (Regret.treeSwapBlockSize M d k)
        (history.length / Regret.treeSwapRestartSize M d k * Regret.treeSwapRestartSize M d k +
          j * Regret.treeSwapBlockSize M d k)).take
        (history.length / Regret.treeSwapBlockSize M d k % M) := by
  apply List.ext_getElem
  · simp [Regret.treeSwapFeedback, (Nat.mod_lt _ hM).le]
  · intro j h1 h2
    have hj : j < history.length / Regret.treeSwapBlockSize M d k % M := by
      simpa [Regret.treeSwapFeedback] using h1
    simp only [Regret.treeSwapFeedback, List.getElem_ofFn, List.getElem_take]
    funext a
    simp only [blockAvg]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hℓ _ ?_]
    rw [Regret.treeSwapRestartSize_eq]
    exact lt_of_lt_digit hj i.isLt

/-! ### Two consecutive levels -/

-- Two consecutive levels: the swapped utility of the shallower level minus the utility of the
-- deeper one is at most `T R` plus one block of the shallower level. The shallower level plays
-- `P c` on its block `c` of `b` rounds; the deeper level plays `Q c` on its block `c` of `b'`
-- rounds, and on the node `c` of `M` such blocks it plays the run of `A` on their averages.
private theorem pair_bound {F : Set (X → ℝ)} (hF : Convex ℝ F)
    (hF01 : ∀ g ∈ F, ∀ s, g s ∈ Set.Icc (0 : ℝ) 1) (A : List (X → ℝ) → PMF X) {M : ℕ} {R : ℝ}
    (hA : ∀ g : Fin M → X → ℝ, (∀ j, g j ∈ F) →
      externalRegret (fun j : Fin M => A ((List.ofFn g).take j)) g ≤ R)
    (hR : 0 ≤ R) {b b' : ℕ} (hM : 0 < M) (hb' : 0 < b') (hb : b = b' * M)
    (ℓ : ℕ → X → ℝ) (hℓ : ∀ t, ℓ t ∈ F) (P Q : ℕ → PMF X)
    (hQ : ∀ c j, j < M → Q (c * M + j) =
      A ((List.ofFn fun j : Fin M => blockAvg ℓ b' (c * b + j * b')).take j))
    (π : X → X) (T : ℕ) :
    ∑ t ∈ range T, utility (ℓ t ∘ π) (P (t / b)) - ∑ t ∈ range T, utility (ℓ t) (Q (t / b')) ≤
      T * R + b := by
  have hb0 : 0 < b := by rw [hb]; positivity
  have hℓ01 : ∀ t a, ℓ t a ∈ Set.Icc (0 : ℝ) 1 := fun t a => hF01 _ (hℓ t) a
  have hℓπ : ∀ t a, (ℓ t ∘ π) a ∈ Set.Icc (0 : ℝ) 1 := fun t a => hℓ01 t (π a)
  -- A block sum of the utilities as `b'` times the average of the block.
  have hblock : ∀ (s : ℕ) a, ∑ i ∈ range b', ℓ (s + i) a = (b' : ℝ) * blockAvg ℓ b' s a := by
    intro s a
    have hb'0 : (b' : ℝ) ≠ 0 := by exact_mod_cast hb'.ne'
    simp only [blockAvg]
    rw [Fin.sum_univ_eq_sum_range (fun i => ℓ (s + i) a) b', mul_div_cancel₀ _ hb'0]
  -- The bound on one block of the shallower level.
  have hwin : ∀ c, ∑ i ∈ range b, (utility (ℓ (c * b + i) ∘ π) (P ((c * b + i) / b)) -
      utility (ℓ (c * b + i)) (Q ((c * b + i) / b'))) ≤ b * R := by
    intro c
    let ls : Fin M → X → ℝ := fun j => blockAvg ℓ b' (c * b + j * b')
    let q : Fin M → PMF X := fun j => A ((List.ofFn ls).take j)
    have hlsF : ∀ j, ls j ∈ F := fun j => blockAvg_mem hF hℓ hb' _
    have hls01 : ∀ j a, ls j a ∈ Set.Icc (0 : ℝ) 1 := fun j a => hF01 _ (hlsF j) a
    let W : X → ℝ := fun a => ∑ i ∈ range b, ℓ (c * b + i) a
    have hsplit : ∀ φ : ℕ → ℝ, ∑ i ∈ range b, φ (c * b + i) =
        ∑ j : Fin M, ∑ i' ∈ range b', φ (c * b + (j * b' + i')) := by
      intro φ
      rw [show b = M * b' by rw [hb, Nat.mul_comm],
        sum_range_mul_eq (fun i => φ (c * (M * b') + i)) b' M,
        ← Fin.sum_univ_eq_sum_range (fun j => ∑ i' ∈ range b', φ (c * (M * b') + (j * b' + i'))) M]
    have hW : ∀ a, W a = ∑ j : Fin M, (b' : ℝ) * ls j a := by
      intro a
      simp only [W]
      rw [hsplit (fun t => ℓ t a)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ls, ← add_assoc]
      exact hblock _ a
    have hS : ∑ i ∈ range b, utility (ℓ (c * b + i) ∘ π) (P ((c * b + i) / b)) =
        utility (W ∘ π) (P c) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [add_div_of_lt (Finset.mem_range.mp hi)]]
      exact (utility_finsetSum (range b) (fun i => ℓ (c * b + i) ∘ π)
        (fun i _ => abs_le_one (hℓπ _)) (P c)).symm
    have hU : ∑ i ∈ range b, utility (ℓ (c * b + i)) (Q ((c * b + i) / b')) =
        ∑ j : Fin M, (b' : ℝ) * utility (ls j) (q j) := by
      rw [hsplit (fun t => utility (ℓ t) (Q (t / b')))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : ∀ i' ∈ range b', (c * b + (↑j * b' + i')) / b' = c * M + ↑j := by
        intro i' hi'
        have : c * b + (↑j * b' + i') = (c * M + ↑j) * b' + i' := by rw [hb]; ring
        rw [this, add_div_of_lt (Finset.mem_range.mp hi')]
      rw [Finset.sum_congr rfl fun i' hi' => by rw [hidx i' hi', hQ c j j.isLt]]
      rw [← utility_finsetSum (range b') (fun i' => ℓ (c * b + (↑j * b' + i')))
        (fun i' _ => abs_le_one (hℓ01 _)), ← utility_mul_left]
      congr 1
      funext a
      simp only [ls, ← add_assoc]
      exact hblock _ a
    -- The guarantee is used at every fixed action `s`, through the supremum that defines the
    -- external regret; no action attaining that supremum is needed.
    have hguar : ∀ s, W s - ∑ j : Fin M, (b' : ℝ) * utility (ls j) (q j) ≤ b * R := by
      intro s
      have h := sum_sub_utility_le hM hls01 q (hA ls hlsF) s
      rw [hW s, ← Finset.sum_sub_distrib]
      have hb'R : (0 : ℝ) ≤ b' := Nat.cast_nonneg _
      calc ∑ j : Fin M, ((b' : ℝ) * ls j s - (b' : ℝ) * utility (ls j) (q j)) =
            (b' : ℝ) * ∑ j : Fin M, (ls j s - utility (ls j) (q j)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (b' : ℝ) * (M * R) := mul_le_mul_of_nonneg_left h hb'R
        _ = b * R := by rw [hb]; push_cast; ring
    have hWb : ∀ a, |(W ∘ π) a| ≤ b := by
      intro a
      have h0 : 0 ≤ W (π a) := Finset.sum_nonneg fun i _ => (hℓ01 _ _).1
      have h1 : W (π a) ≤ b := by
        calc W (π a) ≤ ∑ _i ∈ range b, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hℓ01 _ _).2
          _ = b := by simp
      exact abs_le.2 ⟨by simp only [Function.comp]; linarith, h1⟩
    have hP := utility_le_of_le hWb
      (c := ∑ j : Fin M, (b' : ℝ) * utility (ls j) (q j) + b * R)
      (fun a => by have := hguar (π a); simp only [Function.comp]; linarith) (P c)
    rw [Finset.sum_sub_distrib, hS, hU]
    linarith
  -- The completed blocks, then the last block cut at the horizon: the rounds from `N * b` to `T`,
  -- fewer than `b` since `T < N * b + b`, each add at most `1`.
  set N := T / b with hN
  have hNb : N * b ≤ T := Nat.div_mul_le_self T b
  have hrem : T - N * b ≤ b := by
    have h1 := Nat.mod_lt T hb0
    have h2 := Nat.div_add_mod' T b
    rw [hN]
    omega
  rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ hNb]
  have h1 : ∑ t ∈ range (N * b), (utility (ℓ t ∘ π) (P (t / b)) - utility (ℓ t) (Q (t / b'))) ≤
      N * b * R := by
    rw [sum_range_mul_eq _ b N]
    calc _ ≤ ∑ _c ∈ range N, (b : ℝ) * R := Finset.sum_le_sum fun c _ => hwin c
      _ = N * b * R := by simp; ring
  have h2 : ∑ t ∈ Finset.Ico (N * b) T, (utility (ℓ t ∘ π) (P (t / b)) -
      utility (ℓ t) (Q (t / b'))) ≤ b := by
    calc _ ≤ ∑ _t ∈ Finset.Ico (N * b) T, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
          linarith [utility_le_of_le (abs_le_one (hℓπ t)) (fun a => (hℓπ t a).2) (P (t / b)),
            le_utility_of_le (abs_le_one (hℓ01 t)) (fun a => (hℓ01 t a).1) (Q (t / b'))]
      _ = ((T - N * b : ℕ) : ℝ) := by simp
      _ ≤ b := by exact_mod_cast hrem
  have h3 : (N : ℝ) * b * R ≤ T * R :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hNb) hR
  linarith

/-! ### The levels of TreeSwap -/

-- The play of level `k` on its block `c`: the run of `A` at the node `c / M` after the averages of
-- the node's first `c % M` blocks.
private noncomputable def levelPlay (A : List (X → ℝ) → PMF X) (M d : ℕ) (ℓ : ℕ → X → ℝ)
    (k : Fin d) (c : ℕ) : PMF X :=
  A ((List.ofFn fun j : Fin M => blockAvg ℓ (Regret.treeSwapBlockSize M d k)
    (c / M * Regret.treeSwapRestartSize M d k + j * Regret.treeSwapBlockSize M d k)).take (c % M))

private theorem levelPlay_eq (A : List (X → ℝ) → PMF X) {M : ℕ} (hM : 0 < M) (d : ℕ) (k : Fin d)
    (history : List (X → ℝ)) (ℓ : ℕ → X → ℝ)
    (hℓ : ∀ i < history.length, history.getD i 0 = ℓ i) :
    A (Regret.treeSwapFeedback M d k history) =
      levelPlay A M d ℓ k (history.length / Regret.treeSwapBlockSize M d k) := by
  rw [treeSwapFeedback_eq_take hM d k history ℓ hℓ]
  unfold levelPlay
  rw [Nat.div_div_eq_div_mul, ← Regret.treeSwapRestartSize_eq]

-- The swap-regret bound in the generality the proof gives, derived here: any set of actions, one
-- deterministic learner for `M` rounds whose normalized external regret is at most `R` on every
-- sequence of `M` utilities in `F`, and every horizon `T ≥ M ^ (d - 1)`. The source states the
-- bound for a countable set of actions, utilities in `[0, 1]`, learners for every horizon and
-- `M ^ (d - 1) ≤ T ≤ M ^ d`; `treeSwap_swapRegret_le` below states it so and follows from this one.
theorem treeSwap_swapRegret_le_of_learner {F : Set (X → ℝ)} (hF : Convex ℝ F)
    (hF01 : ∀ g ∈ F, ∀ s, g s ∈ Set.Icc (0 : ℝ) 1) (A : List (X → ℝ) → PMF X) {M : ℕ} {R : ℝ}
    (hA : ∀ g : Fin M → X → ℝ, (∀ j, g j ∈ F) →
      externalRegret (fun j : Fin M => A ((List.ofFn g).take j)) g ≤ R)
    {d T : ℕ} (hM : 2 ≤ M) (hd : 1 ≤ d) (hT : M ^ (d - 1) ≤ T)
    (f : Fin T → X → ℝ) (hf : ∀ t, f t ∈ F) :
    swapRegret (fun t : Fin T => treeSwap A M d hd ((List.ofFn f).take t)) f ≤ R + 3 / d := by
  have hM0 : 0 < M := by omega
  have hT1 : 0 < T := lt_of_lt_of_le (Nat.one_le_pow _ _ hM0) hT
  have hR : 0 ≤ R := nonneg_of_guarantee hF01 A hA hM0 (hf ⟨0, hT1⟩)
  -- The utilities, extended beyond round `T` by the first one, so that they stay in `F`.
  let ℓ : ℕ → X → ℝ := fun s => if h : s < T then f ⟨s, h⟩ else f ⟨0, hT1⟩
  have hℓF : ∀ s, ℓ s ∈ F := fun s => by
    by_cases h : s < T
    · simp only [ℓ, h, dite_true]; exact hf _
    · simp only [ℓ, h, dite_false]; exact hf _
  have hℓ01 : ∀ s a, ℓ s a ∈ Set.Icc (0 : ℝ) 1 := fun s a => hF01 _ (hℓF s) a
  have hfℓ : ∀ t : Fin T, f t = ℓ t := fun t => by simp [ℓ, t.isLt]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set D : ℝ := ((d' + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  let bl : Fin (d' + 1) → ℕ := fun k => Regret.treeSwapBlockSize M (d' + 1) k
  let y : Fin (d' + 1) → ℕ → PMF X := fun k t => levelPlay A M (d' + 1) ℓ k (t / bl k)
  have hplay : ∀ (t : Fin T) k,
      A (Regret.treeSwapFeedback M (d' + 1) k ((List.ofFn f).take t)) = y k t := by
    intro t k
    have hlen : ((List.ofFn f).take t).length = t := by simp [t.isLt.le]
    rw [levelPlay_eq A hM0 (d' + 1) k _ ℓ fun i hi => ?_, hlen]
    rw [hlen] at hi
    simp [ℓ, List.getD_eq_getElem?_getD, hi, lt_trans hi t.isLt]
  have : Nonempty (X → X) := ⟨id⟩
  refine ciSup_le fun π => ?_
  let S : Fin (d' + 1) → ℝ := fun k => ∑ t ∈ range T, utility (ℓ t ∘ π) (y k t)
  let U : Fin (d' + 1) → ℝ := fun k => ∑ t ∈ range T, utility (ℓ t) (y k t)
  -- The swapped utility minus the utility, as the average over the levels.
  have hterm : ∀ t : Fin T, ∑' i, (treeSwap A M (d' + 1) hd ((List.ofFn f).take t) i).toReal *
      (f t (π i) - f t i) =
        (∑ k, (utility (ℓ t ∘ π) (y k t) - utility (ℓ t) (y k t))) / D := by
    intro t
    have e1 : ∑' i, (treeSwap A M (d' + 1) hd ((List.ofFn f).take t) i).toReal *
        (f t (π i) - f t i) =
          utility (f t ∘ π) (treeSwap A M (d' + 1) hd ((List.ofFn f).take t)) -
            utility (f t) (treeSwap A M (d' + 1) hd ((List.ofFn f).take t)) := by
      unfold utility
      simp_rw [mul_sub]
      exact (summable_mul (g := f t ∘ π) (abs_le_one fun a => hF01 _ (hf t) (π a)) _).tsum_sub
        (summable_mul (abs_le_one (hF01 _ (hf t))) _)
    rw [e1, hfℓ t, utility_treeSwap A M (d' + 1) hd _ (g := ℓ t ∘ π)
      (abs_le_one fun a => hℓ01 t (π a)),
      utility_treeSwap A M (d' + 1) hd _ (abs_le_one (hℓ01 t)), ← sub_div,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hplay t k]
  have hsw : ∑' i, ∑ t : Fin T, (treeSwap A M (d' + 1) hd ((List.ofFn f).take t) i).toReal *
      (f t (π i) - f t i) = (∑ k, (S k - U k)) / D := by
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul (B := 1) (fun a => by
        have h1 := hF01 _ (hf t) (π a)
        have h2 := hF01 _ (hf t) a
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩) _)]
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range
      (fun t => ∑ k, (utility (ℓ t ∘ π) (y k t) - utility (ℓ t) (y k t))) T, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_sub_distrib _ _
  -- Telescoping over the levels: the pairs `(k.castSucc, k.succ)` for `k : Fin d'` are all `d - 1`
  -- pairs of adjacent levels, the pair of the two deepest levels included.
  have htel : ∑ k, (S k - U k) =
      S (Fin.last d') - U 0 + ∑ k : Fin d', (S k.castSucc - U k.succ) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc S, Fin.sum_univ_succ U,
      Finset.sum_sub_distrib]
    ring
  have hSl : S (Fin.last d') ≤ T := by
    calc S (Fin.last d') ≤ ∑ _t ∈ range T, (1 : ℝ) := Finset.sum_le_sum fun t _ =>
          utility_le_of_le (abs_le_one fun a => hℓ01 t (π a)) (fun a => (hℓ01 t (π a)).2) _
      _ = T := by simp
  have hU0 : 0 ≤ U 0 := Finset.sum_nonneg fun t _ =>
    le_utility_of_le (abs_le_one (hℓ01 t)) (fun a => (hℓ01 t a).1) _
  have hpair : ∀ k : Fin d', S k.castSucc - U k.succ ≤ T * R + bl k.castSucc := by
    intro k
    have hk := k.isLt
    have hbs : bl k.castSucc = M ^ (d' - k) := by
      simp only [bl, Regret.treeSwapBlockSize, Fin.val_castSucc]
      congr 1
      omega
    have hbs' : bl k.succ = M ^ (d' - k - 1) := by
      simp only [bl, Regret.treeSwapBlockSize, Fin.val_succ]
      congr 1
      omega
    have hb : bl k.castSucc = bl k.succ * M := by
      rw [hbs, hbs', ← pow_succ]
      congr 1
      omega
    have hrs : Regret.treeSwapRestartSize M (d' + 1) k.succ = bl k.castSucc := by
      simp [bl, Regret.treeSwapRestartSize, Regret.treeSwapBlockSize]
    have hQ : ∀ c j, j < M → levelPlay A M (d' + 1) ℓ k.succ (c * M + j) =
        A ((List.ofFn fun j : Fin M =>
          blockAvg ℓ (bl k.succ) (c * bl k.castSucc + j * bl k.succ)).take j) := by
      intro c j hj
      have hcj : (c * M + j) / M = c := add_div_of_lt hj
      have hcj' : (c * M + j) % M = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp only [levelPlay, hcj, hcj', hrs]
      rfl
    exact pair_bound hF hF01 A hA hR hM0 (pow_pos hM0 _) hb ℓ hℓF
      (levelPlay A M (d' + 1) ℓ k.castSucc) (levelPlay A M (d' + 1) ℓ k.succ) hQ π T
  have hbsum : (∑ k : Fin d', (bl k.castSucc : ℝ)) ≤ 2 * T := by
    have e : ∀ k : Fin d', bl k.castSucc = M ^ (d' - k) := by
      intro k
      simp only [bl, Regret.treeSwapBlockSize, Fin.val_castSucc]
      congr 1
      omega
    have h1 := sum_pow_sub_le hM d'
    have h2 : M ^ d' ≤ T := by simpa using hT
    have h3 : ∑ k : Fin d', bl k.castSucc ≤ 2 * T := by
      rw [Finset.sum_congr rfl fun k _ => e k]
      omega
    exact_mod_cast h3
  have htot : ∑ k, (S k - U k) ≤ 3 * T + D * (T * R) := by
    rw [htel]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpair k
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hTR : 0 ≤ (T : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) hR
    have hd'D : (d' : ℝ) ≤ D := by rw [hD]; push_cast; linarith
    nlinarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  change (∑' i, ∑ t : Fin T, (treeSwap A M (d' + 1) hd ((List.ofFn f).take t) i).toReal *
      (f t (π i) - f t i)) / T ≤ R + 3 / D
  rw [hsw, div_div, div_le_iff₀ (mul_pos hD0 hTpos)]
  calc ∑ k, (S k - U k) ≤ 3 * T + D * (T * R) := htot
    _ = (R + 3 / D) * (D * T) := by field_simp; ring

/-- **Swap regret of TreeSwap over a countable set of actions.** Fix a countable set $X$ of actions
and a class $F \subseteq [0,1]^X$ of utilities closed under convex combinations. A probability
distribution $x$ on $X$ is given by masses $x[s] \ge 0$ with $\sum_s x[s] = 1$, which on a countable
set with the discrete σ-algebra describe every probability measure, and the utility of $x$ for
$f \in F$ is the expectation $f(x) = \sum_s x[s]\, f[s]$. For every horizon $n \ge 1$, let $A_n$ be
a deterministic learner for $n$ rounds, which plays the distribution $A_n(h)$ after each finite list
$h$ of utilities, and let $R(n)$ be a real number such that for every $g_1, \dots, g_n \in F$,
$$\sup_{s^\star \in X} \frac1n \sum_{j=1}^n \big(g_j[s^\star] - g_j(A_n(g_1, \dots, g_{j-1}))\big)
\le R(n).$$
Let $M \ge 2$ and $d \ge 1$ be integers, $T$ an integer with $M^{d-1} \le T \le M^d$, and
$f^{(1)}, \dots, f^{(T)} \in F$. In round $t$, TreeSwap plays
$x^{(t)} = \frac1d \sum_{k=0}^{d-1} A_M(h_k)$, where, with $b_k = M^{d-k-1}$ and $n = t - 1$, the
list $h_k$ consists of the averages $\frac1{b_k} \sum_{i=1}^{b_k} f^{(s+i)}$ for
$s = \lfloor n / (M b_k) \rfloor M b_k + j\, b_k$ and $0 \le j < \lfloor n / b_k \rfloor \bmod M$:
the blocks of $b_k$ rounds completed since level $k$ last began anew, which it does every $M b_k$
rounds. Then
$$\sup_{\pi : X \to X} \frac1T \sum_{i \in X} \sum_{t=1}^T x^{(t)}[i]\,
\big(f^{(t)}[\pi(i)] - f^{(t)}[i]\big) \le R(M) + \frac3d.$$
As TreeSwap's distributions depend only on the earlier utilities, the bound holds against every
adaptive adversary, which chooses each utility after seeing the distributions played so far. The
countability of $X$ and the bound $T \le M^d$ are kept as the source states them, but the proof
uses neither: the bound holds for every set of actions and every $T \ge M^{d-1}$, and it uses only
the learner for $M$ rounds.

Source: [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0:
an efficient reduction for large action spaces* (Section 2.1, pp. 9–10, and Section 3, Assumption 1,
Theorem 3.1, p. 12, Algorithm 1, p. 13, and the proof of Theorem 3.1, pp. 13–14)][dagan2023swap],
for a countable set of actions with the discrete σ-algebra and utilities in $[0, 1]$, as here, and
learners that face an adaptive adversary; here the learners are deterministic, so that a bound for
every sequence of utilities is a bound against every adaptive adversary. -/
theorem treeSwap_swapRegret_le [_hX : Countable X] {F : Set (X → ℝ)} (hF : Convex ℝ F)
    (hF01 : ∀ g ∈ F, ∀ s, g s ∈ Set.Icc (0 : ℝ) 1) (A : ℕ → List (X → ℝ) → PMF X) (R : ℕ → ℝ)
    (hA : ∀ n, 1 ≤ n → ∀ g : Fin n → X → ℝ, (∀ j, g j ∈ F) →
      externalRegret (fun j : Fin n => A n ((List.ofFn g).take j)) g ≤ R n)
    {M d T : ℕ} (hM : 2 ≤ M) (hd : 1 ≤ d) (hT : M ^ (d - 1) ≤ T) (_hTmax : T ≤ M ^ d)
    (f : Fin T → X → ℝ) (hf : ∀ t, f t ∈ F) :
    swapRegret (fun t : Fin T => treeSwap (A M) M d hd ((List.ofFn f).take t)) f ≤
      R M + 3 / d :=
  treeSwap_swapRegret_le_of_learner hF hF01 (A M) (hA M (by omega)) hM hd hT f hf

end MathlibExt.GameTheory.CountableRegret
