/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random probes versus randomized depth-first search in a binary tree

To find one of $G$ solutions among the $N = 2^d$ leaves of a complete binary tree of depth $d$, is
it better to follow random paths from the root until one ends at a solution, or to search the tree
depth first in a random order? A leaf is a path $\omega \in \{\mathrm{false}, \mathrm{true}\}^d$
from the root, and the solutions form a set $S$ of $G$ leaves. Randomized depth-first search chooses
at every node by a fair coin which subtree it searches first, searches that subtree before the other
one, and stops at the first solution.

* `dfsMean`: the expected number $T$ of leaves visited by randomized depth-first search, defined by
  the recursion on the tree.
* `clustered`, `spread`: the set of the $2^k$ leaves of one subtree of depth $k$, and a set with one
  leaf in each of the $2^k$ subtrees of depth $d - k$.
* `hasSum_probes`: for $G \ge 1$ solutions, independent uniformly random paths reach a first
  solution after $N/G$ probes on average, wherever the solutions lie.
* `dfsMean_bounds`: for $G \ge 1$ solutions, $(N/G + 1)/2 \le T \le (N - G)/2 + 1$.
* `dfsMean_div_bounds`: for $G \ge 1$ solutions, the ratio of $T$ to the mean number $N/G$ of probes
  lies between $(1 + G/N)/2$ and $G(N - G + 2)/(2N)$.
* `dfsMean_clustered`, `dfsMean_spread`: for $k \le d$, clustered solutions, $G = 2^k$ of them,
  attain the upper bound, and spread solutions, $G = 2^k$ of them, attain the lower bound.

**Reading.** Random probing costs $N/G$ wherever the solutions lie. Randomized depth-first search
costs a little more than half of that when the solutions are spread out, and $(N - G)/2 + 1$ when
they fill one subtree, about $G/2$ times the cost of probing when $G$ is much smaller than $N$.
Which search is better depends on how the solutions are laid out, not only on their number: for
$N = 1024$ and $G = 32$, depth-first search visits $16.5$ leaves on average with spread solutions
and $497$ with clustered ones, against $32$ probes.

## References

* D. E. Knuth, *Estimating the efficiency of backtrack programs*, Mathematics of Computation 29
  (1975), 121–136.
-/

@[expose] public section

namespace Cslib.Planning.ProbesVersusBacktracking

open Finset

/-- **Mean cost of randomized depth-first search.** The expected number $T(S)$ of leaves visited by
randomized depth-first search on the complete binary tree of depth $d$ whose solutions form the set
$S$ of leaves. At every node the search chooses by a fair coin which subtree it searches first; it
searches that subtree, and goes to the other one only if the first holds no solution; it stops at
the first solution, or after all $2^d$ leaves if there is none. The value is defined by the
recursion on the tree: $T(S) = 1$ at depth $0$, the single leaf being visited. At depth $d + 1$,
with $L = \{\omega : (\mathrm{false}, \omega) \in S\}$ and
$R = \{\omega : (\mathrm{true}, \omega) \in S\}$ the solutions in the subtrees of the first steps
false and true, a subtree searched first that holds a solution costs its own mean, and one that
holds none costs its $2^d$ leaves and then the mean of the other subtree: $T(S) = (A + B)/2$, where
$A = T(L)$ if $L$ is nonempty and $A = 2^d + T(R)$ otherwise, and $B = T(R)$ if $R$ is nonempty and
$B = 2^d + T(L)$ otherwise. -/
noncomputable def dfsMean : (d : ℕ) → Finset (Fin d → Bool) → ℝ
  | 0, _ => 1
  | d + 1, S =>
    let L : Finset (Fin d → Bool) := {ω | Fin.cons false ω ∈ S}
    let R : Finset (Fin d → Bool) := {ω | Fin.cons true ω ∈ S}
    ((if 0 < #L then dfsMean d L else 2 ^ d + dfsMean d R) +
      (if 0 < #R then dfsMean d R else 2 ^ d + dfsMean d L)) / 2

/-- **Clustered solutions.** The set of leaves of one subtree of depth $k$ of the tree of depth $d$:
the leaves whose first $d - k$ steps are false; for $k \ge d$ it is the set of all leaves. -/
def clustered (d k : ℕ) : Finset (Fin d → Bool) :=
  {ω | ∀ j : Fin d, (j : ℕ) < d - k → ω j = false}

/-- **Spread solutions.** The set of leaves of the tree of depth $d$ with one leaf in each subtree
of depth $d - k$ below the first $k$ steps: the leaves whose steps after the $k$-th are all false;
for $k \ge d$ it is the set of all leaves. -/
def spread (d k : ℕ) : Finset (Fin d → Bool) :=
  {ω | ∀ j : Fin d, k ≤ (j : ℕ) → ω j = false}

section Proofs

-- the solutions in the subtree reached by the first step `b`, written as paths of that subtree
private def subtree {d : ℕ} (b : Bool) (S : Finset (Fin (d + 1) → Bool)) : Finset (Fin d → Bool) :=
  {ω | Fin.cons b ω ∈ S}

-- the solutions of a tree are those of its two subtrees
private lemma card_subtree {d : ℕ} (S : Finset (Fin (d + 1) → Bool)) :
    #S = #(subtree false S) + #(subtree true S) := by
  conv_lhs => rw [← Finset.filter_univ_mem S]
  unfold subtree
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (d + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

-- a tree of depth `d` has `2 ^ d` leaves
private lemma card_le {d : ℕ} (S : Finset (Fin d → Bool)) : #S ≤ 2 ^ d :=
  S.card_le_univ.trans (by simp)

private lemma dfsMean_succ {d : ℕ} (S : Finset (Fin (d + 1) → Bool)) :
    dfsMean (d + 1) S =
      ((if 0 < #(subtree false S) then dfsMean d (subtree false S)
          else 2 ^ d + dfsMean d (subtree true S)) +
        (if 0 < #(subtree true S) then dfsMean d (subtree true S)
          else 2 ^ d + dfsMean d (subtree false S))) / 2 := rfl

/-- For positive `a` and `b` and nonnegative `n`, the ratio of `n` to their arithmetic mean
is at most the average of `n / a` and `n / b`. -/
private lemma amhm_le {n a b : ℝ} (hn : 0 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    n * 2 / (a + b) ≤ (n / a + n / b) / 2 := by
  field_simp
  linarith [mul_nonneg hn (sq_nonneg (a - b))]

/-- If `g ≥ 1` and `t` satisfies the DFS bounds for `n` leaves and `g` solutions, the mean
`(t + (n + t)) / 2` with an empty sibling satisfies the bounds for twice as many leaves. -/
private lemma dfsMean_bounds_one_child {n g t : ℝ} (hg : 1 ≤ g)
    (h : (n / g + 1) / 2 ≤ t ∧ t ≤ (n - g) / 2 + 1) :
    (n * 2 / g + 1) / 2 ≤ (t + (n + t)) / 2 ∧ (t + (n + t)) / 2 ≤ (n * 2 - g) / 2 + 1 := by
  rw [mul_two, add_div n n]
  constructor
  · have : n / g ≤ n := by linarith only [h.1, h.2, hg]
    linarith only [h.1, this]
  · linarith only [h.2]

-- the set of all leaves
private lemma card_univ_leaves (d : ℕ) : #(univ : Finset (Fin d → Bool)) = 2 ^ d := by
  simp

private lemma subtree_univ {d : ℕ} (b : Bool) :
    subtree b (univ : Finset (Fin (d + 1) → Bool)) = univ := by
  ext ω
  simp [subtree]

private lemma dfsMean_univ : ∀ d : ℕ, dfsMean d univ = 1
  | 0 => rfl
  | d + 1 => by
    rw [dfsMean_succ, subtree_univ, subtree_univ, card_univ_leaves, dfsMean_univ d]
    simp

-- the subtree of depth `d` holds all solutions
private lemma clustered_self (d : ℕ) : clustered d d = univ := by
  ext ω
  simp [clustered]

private lemma clustered_succ_left {d k : ℕ} (hk : k ≤ d) :
    subtree false (clustered (d + 1) k) = clustered d k := by
  ext ω
  simp [subtree, clustered, Fin.forall_fin_succ, Nat.succ_sub hk]

private lemma clustered_succ_right {d k : ℕ} (hk : k ≤ d) :
    subtree true (clustered (d + 1) k) = ∅ := by
  ext ω
  simp [subtree, clustered, Fin.forall_fin_succ, Nat.succ_sub hk]

-- with one solution, the two layouts agree
private lemma spread_zero (d : ℕ) : spread d 0 = clustered d 0 := by
  ext ω
  simp only [spread, clustered, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h j _ => h j (Nat.zero_le _), fun h j _ => h j (by simp)⟩

private lemma spread_succ (d k : ℕ) (b : Bool) :
    subtree b (spread (d + 1) (k + 1)) = spread d k := by
  ext ω
  simp [subtree, spread, Fin.forall_fin_succ]

end Proofs

/-- **Random probing needs $N/G$ probes on average, wherever the $G \ge 1$ solutions lie.** A probe
follows a uniformly random path from the root, so it ends at a solution with probability $p = G/N$;
with independent probes, the $(k + 1)$-th probe is the first to end at a solution with probability
$(1 - p)^k p$. Let $S$ be a set of $G \ge 1$ of the $N = 2^d$ leaves of the complete binary tree of
depth $d$, the solutions, and $p = G/N$. Then the series $\sum_{k \ge 0} (k + 1)(1 - p)^k p$, the
mean number of probes, converges to $N/G$.

Source: probing a search tree by random paths from the root is, in substance, the method of D. E.
Knuth (Mathematics of Computation, 1975), there used to estimate the size of a backtrack tree.
Derived here: this mean and its proof. -/
theorem hasSum_probes {d : ℕ} (S : Finset (Fin d → Bool)) (hS : 0 < #S) :
    HasSum (fun k : ℕ => (k + 1) * (1 - #S / 2 ^ d : ℝ) ^ k * (#S / 2 ^ d))
      (2 ^ d / #S) := by
  set p : ℝ := #S / 2 ^ d with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    exact_mod_cast card_le S
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith)
  have h3 := (h1.add h2).mul_right p
  convert h3 using 1
  · funext k
    ring
  · rw [sub_sub_cancel, hp]
    field_simp
    ring

/-- **For every set of $G \ge 1$ of the $N$ leaves as solutions, randomized depth-first search
visits between $(N/G + 1)/2$ and $(N - G)/2 + 1$ leaves on average.** When both subtrees hold
solutions the mean is the average of theirs, and the inequality $(1/a + 1/b)(a + b) \ge 4$ gives the
lower bound; when one holds none, the mean is that of the other plus half of its leaves. Let $S$ be
a set of $G \ge 1$ of the $N = 2^d$ leaves of the complete binary tree of depth $d$, the solutions,
and $T$ the expected number of leaves visited by randomized depth-first search. Then:

1. $(N/G + 1)/2 \le T$;
2. $T \le (N - G)/2 + 1$.

Source: derived here, with its proof. -/
theorem dfsMean_bounds {d : ℕ} (S : Finset (Fin d → Bool)) (hS : 0 < #S) :
    ((2 : ℝ) ^ d / #S + 1) / 2 ≤ dfsMean d S ∧
      dfsMean d S ≤ ((2 : ℝ) ^ d - #S) / 2 + 1 := by
  induction d with
  | zero =>
    have h1 : #S = 1 := le_antisymm (by simpa using card_le S) hS
    simp [dfsMean, h1]
  | succ d ih =>
    have hsum := card_subtree S
    have hd : (0 : ℝ) ≤ 2 ^ d := by positivity
    rw [dfsMean_succ, hsum, pow_succ]
    push_cast
    by_cases hL : 0 < #(subtree false S) <;> by_cases hR : 0 < #(subtree true S)
    · obtain ⟨l1, l2⟩ := ih (subtree false S) hL
      obtain ⟨r1, r2⟩ := ih (subtree true S) hR
      simp only [hL, hR, ↓reduceIte]
      constructor
      · have hL' : (0 : ℝ) < #(subtree false S) := by exact_mod_cast hL
        have hR' : (0 : ℝ) < #(subtree true S) := by exact_mod_cast hR
        linarith only [l1, r1, amhm_le hd hL' hR']
      · have hle : (#(subtree false S) : ℝ) ≤ 2 ^ d := by exact_mod_cast card_le (subtree false S)
        have hre : (#(subtree true S) : ℝ) ≤ 2 ^ d := by exact_mod_cast card_le (subtree true S)
        linarith only [l2, r2, hle, hre]
    · rw [ite_eq_left hL, ite_eq_right hR, Nat.eq_zero_of_not_pos hR, Nat.cast_zero, add_zero]
      exact dfsMean_bounds_one_child (by exact_mod_cast hL) (ih _ hL)
    · rw [ite_eq_right hL, ite_eq_left hR, Nat.eq_zero_of_not_pos hL, Nat.cast_zero, zero_add,
        add_comm (2 ^ d + _)]
      exact dfsMean_bounds_one_child (by exact_mod_cast hR) (ih _ hR)
    · exfalso
      omega

/-- **For every set of $G \ge 1$ of the $N$ leaves as solutions, randomized depth-first search costs
between $(1 + G/N)/2$ and $G(N - G + 2)/(2N)$ times the mean number $N/G$ of random probes.** Let
$S$ be a set of $G \ge 1$ of the $N = 2^d$ leaves of the complete binary tree of depth $d$, the
solutions, and $T$ the expected number of leaves visited by randomized depth-first search. Then:

1. $(1 + G/N)/2 \le T/(N/G)$;
2. $T/(N/G) \le G(N - G + 2)/(2N)$.

Source: derived here, with its proof, from the two bounds on $T$. -/
theorem dfsMean_div_bounds {d : ℕ} (S : Finset (Fin d → Bool)) (hS : 0 < #S) :
    (1 + #S / (2 : ℝ) ^ d) / 2 ≤ dfsMean d S / (2 ^ d / #S) ∧
      dfsMean d S / (2 ^ d / #S) ≤ #S * (2 ^ d - #S + 2) / (2 * 2 ^ d) := by
  obtain ⟨h1, h2⟩ := dfsMean_bounds S hS
  have hG : (0 : ℝ) < #S := by exact_mod_cast hS
  have hN : (0 : ℝ) < 2 ^ d := by positivity
  rw [div_div_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hN]
    have := mul_le_mul_of_nonneg_right h1 hG.le
    calc (1 + #S / (2 : ℝ) ^ d) / 2 * 2 ^ d =
          (2 ^ d / #S + 1) / 2 * #S := by field_simp
      _ ≤ dfsMean d S * #S := this
  · rw [div_le_div_iff₀ hN (by positivity)]
    have := mul_le_mul_of_nonneg_right h2 hG.le
    nlinarith

/-- **When the $2^k$ solutions fill one subtree of depth $k \le d$, randomized depth-first search
visits $(N - G)/2 + 1$ leaves on average, the upper bound.** At each level above the subtree, half
of the time the search first visits all leaves of the empty half. Let $k \le d$ and let $S$ be the
set of the leaves of one subtree of depth $k$ of the tree of depth $d$, the leaves whose first
$d - k$ steps are false. Then:

1. $S$ has $G = 2^k$ leaves;
2. the expected number of leaves visited by randomized depth-first search is $(2^d - 2^k)/2 + 1$.

Source: derived here, with its proof. -/
theorem dfsMean_clustered {d k : ℕ} (hk : k ≤ d) :
    #(clustered d k) = 2 ^ k ∧
      dfsMean d (clustered d k) = ((2 : ℝ) ^ d - 2 ^ k) / 2 + 1 := by
  induction d generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [clustered_self]
    exact ⟨card_univ_leaves 0, by rw [dfsMean_univ]; norm_num⟩
  | succ d ih =>
    rcases Nat.lt_or_ge d k with h | h
    · obtain rfl : k = d + 1 := by omega
      rw [clustered_self]
      exact ⟨card_univ_leaves _, by rw [dfsMean_univ]; ring⟩
    · obtain ⟨ih1, ih2⟩ := ih h
      have hpos : 0 < 2 ^ k := by positivity
      refine ⟨by rw [card_subtree, clustered_succ_left h, clustered_succ_right h, ih1,
        card_empty, add_zero], ?_⟩
      rw [dfsMean_succ, clustered_succ_left h, clustered_succ_right h, ih1, card_empty]
      simp only [hpos, lt_irrefl, ↓reduceIte]
      rw [ih2, pow_succ]
      ring

/-- **When each of the $2^k$ subtrees of depth $d - k$ holds one solution, $k \le d$, randomized
depth-first search visits $(N/G + 1)/2$ leaves on average, the lower bound.** The search enters one
of these subtrees, which holds one solution among $2^{d - k}$ leaves. Let $k \le d$ and let $S$ be
the set of the leaves of the tree of depth $d$ whose steps after the $k$-th are all false, one in
each subtree of depth $d - k$ below the first $k$ steps. Then:

1. $S$ has $G = 2^k$ leaves;
2. the expected number of leaves visited by randomized depth-first search is $(2^{d - k} + 1)/2$.

Source: derived here, with its proof. -/
theorem dfsMean_spread {d k : ℕ} (hk : k ≤ d) :
    #(spread d k) = 2 ^ k ∧
      dfsMean d (spread d k) = ((2 : ℝ) ^ (d - k) + 1) / 2 := by
  induction d generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [spread_zero]
    obtain ⟨h1, h2⟩ := dfsMean_clustered (d := 0) (k := 0) le_rfl
    exact ⟨h1, by rw [h2]; norm_num⟩
  | succ d ih =>
    cases k with
    | zero =>
      rw [spread_zero]
      obtain ⟨h1, h2⟩ := dfsMean_clustered (d := d + 1) (k := 0) (Nat.zero_le _)
      exact ⟨h1, by rw [h2]; norm_num; ring⟩
    | succ k =>
      obtain ⟨ih1, ih2⟩ := ih (k := k) (by omega)
      have hpos : 0 < 2 ^ k := by positivity
      constructor
      · rw [card_subtree, spread_succ, spread_succ, ih1]
        ring
      · rw [dfsMean_succ, spread_succ, spread_succ, ih1]
        simp only [hpos, ↓reduceIte]
        rw [ih2, Nat.add_sub_add_right]
        ring

end Cslib.Planning.ProbesVersusBacktracking
