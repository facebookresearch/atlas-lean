/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.TFAE

/-!
# Maximizing Lipschitz functions with finitely many evaluations

Let $X$ be a nonempty pseudometric space, $L > 0$, $n \ge 1$ an integer and $\varepsilon \ge 0$.
A deterministic adaptive algorithm with $n$ evaluations chooses each point at which it evaluates
a function $f : X \to \mathbb{R}$ from the values seen so far, and after $n$ evaluations
recommends a point of $X$ from the $n$ values. The following are equivalent:

1. some such algorithm recommends, for every $L$-Lipschitz $f$, a point $\hat x$ with
   $f(x) \le f(\hat x) + L\varepsilon$ for every $x$;
2. some $n$ fixed points $c_1, \dots, c_n$ have this property when one recommends a point $c_i$
   with the largest value;
3. $n$ closed balls of radius $\varepsilon$ with centres in $X$ cover $X$.

So, in the worst case over $L$-Lipschitz functions and for a given number $n \ge 1$ of evaluations,
adaptive choice of the evaluation points does not help. For $n = 0$ the equivalence can fail: on a
one-point space, recommending the point without any evaluation has error $0$, while the covering
number is not $0$.

## Main definitions

* `observations q f k`: the values seen in the first `k` evaluations of `f` by the query rule `q`.

## Main results

* `tfae_lipschitz_maximization`: the equivalence of the three statements.

## Implementation notes

An algorithm is a query rule and a recommendation rule, two maps `List ℝ → X`. For the lower
bound, the algorithm is run on the zero function. If the recommendation `x̂` and all queries but
one nearest to `x̂` leave a point `x` uncovered, a function built from distances to `x`, `x̂` and
the queries vanishes at every query, so the algorithm still recommends `x̂`, while
`f(x) > f(x̂) + Lε`.

## References

* Y. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Kluwer Academic
  Publishers, 2004 (not read; unverified).
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning, 2014 (not read;
  unverified).
-/

@[expose] public section

open Set
open scoped NNReal

namespace LipschitzMaximization

variable {X : Type*}

/-- **Values seen by an adaptive choice of evaluation points.** Let $X$ be a set, $f : X \to
\mathbb{R}$ and let $q$ give a point of $X$ for every finite list of real numbers. The first
evaluation is at $x_1 = q(())$, for the empty list, and after the values $f(x_1), \dots, f(x_i)$ the
next one is at $x_{i + 1} = q(f(x_1), \dots, f(x_i))$. For a natural number $k$ this is the list
$(f(x_1), \dots, f(x_k))$.

Source: introduced here. -/
def observations (q : List ℝ → X) (f : X → ℝ) : ℕ → List ℝ
  | 0 => []
  | k + 1 => observations q f k ++ [f (q (observations q f k))]

-- A function that agrees with `g` at the first `k` queries made on `g` is seen as `g`.
private theorem observations_eq_of_forall_lt (q : List ℝ → X) {f g : X → ℝ} {k : ℕ}
    (h : ∀ i < k, f (q (observations q g i)) = g (q (observations q g i))) :
    observations q f k = observations q g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [observations, observations, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

-- A query rule that queries `c i` at step `i` sees the values `f (c 0), …, f (c (k - 1))`.
private theorem observations_nonadaptive (c : ℕ → X) (f : X → ℝ) (k : ℕ) :
    observations (fun l => c l.length) f k = List.ofFn fun i : Fin k => f (c i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [observations, ih, List.length_ofFn, List.ofFn_succ', List.concat_eq_append]
    rfl

variable [PseudoMetricSpace X]

private theorem le_add_of_dist_le {L ε : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) {x y : X}
    (h : dist x y ≤ ε) : f x ≤ f y + L * ε := by
  have h1 : f x - f y ≤ L * dist x y := by
    have h0 := hf.dist_le_mul x y
    rw [Real.dist_eq] at h0
    exact (le_abs_self _).trans h0
  have h2 : (L : ℝ) * dist x y ≤ L * ε := mul_le_mul_of_nonneg_left h L.coe_nonneg
  linarith

private theorem exists_fin_cover [Nonempty X] {ε : ℝ≥0} {n : ℕ}
    (h : Metric.coveringNumber ε (univ : Set X) ≤ n) :
    ∃ c : Fin n → X, ∀ x, ∃ j, dist x (c j) ≤ ε := by
  obtain ⟨C, -, hCfin, hC, hCcard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set l := hCfin.toFinset.toList
  have hlen : l.length ≤ n := by
    rw [Finset.length_toList, ← Nat.cast_le (α := ℕ∞), ← hCfin.encard_eq_coe_toFinset_card,
      hCcard]
    exact h
  refine ⟨fun j => l.getD j x₀, fun x => ?_⟩
  have hx := Metric.isCover_iff_subset_iUnion_closedBall.1 hC (mem_univ x)
  simp only [mem_iUnion, Metric.mem_closedBall] at hx
  obtain ⟨y, hyC, hy⟩ := hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show y ∈ l by simpa [l] using hyC)
  exact ⟨⟨k, hk.trans_le hlen⟩, by simpa [List.getElem?_eq_getElem hk] using hy⟩

-- The lower bound: an algorithm with `n` evaluations and the guarantee `Lε` gives `n` points
-- within `ε` of every point, the recommendation on the zero function and all its queries but one
-- nearest to that recommendation.
private theorem coveringNumber_le_of_algorithm {L : ℝ≥0} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0)
    {ε : ℝ≥0} {q r : List ℝ → X}
    (hqr : ∀ f : X → ℝ, LipschitzWith L f → ∀ x, f x ≤ f (r (observations q f n)) + L * ε) :
    Metric.coveringNumber ε (univ : Set X) ≤ n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  set z : X → ℝ := fun _ => 0
  set p : Fin n → X := fun k => q (observations q z k)
  set xh := r (observations q z n)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k => dist xh (p k)) hne
  set t : Fin n → X := fun k => if k = k₀ then xh else p k
  have hcov : Metric.IsCover ε univ (range t) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x _
    by_contra hx
    have hxt : ∀ k, (ε : ℝ) < dist x (t k) := fun k =>
      not_le.1 fun h => hx (mem_iUnion₂.2 ⟨t k, mem_range_self k, h⟩)
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun k => dist x (p k)) hne
    set D := dist x xh
    set a := min (dist x (p j)) D
    set b := min (dist xh (p k₀)) (D - a)
    set f : X → ℝ := fun w => L * max (min 0 (dist w xh - b)) (a - dist w x)
    have ha0 : 0 ≤ a := le_min dist_nonneg dist_nonneg
    have haD : a ≤ D := min_le_right _ _
    have hb0 : 0 ≤ b := le_min dist_nonneg (by linarith)
    have hbD : b ≤ D - a := min_le_right _ _
    have hf : LipschitzWith L f := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
        rw [sub_sub_sub_cancel_right]
        exact abs_dist_sub_le w w' xh
      · rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact abs_dist_sub_le w w' x
    -- `f` vanishes at every query made on the zero function
    have hfp : ∀ i < n, f (q (observations q z i)) = z (q (observations q z i)) := by
      intro i hi
      have h1 : a ≤ dist (p ⟨i, hi⟩) x :=
        (min_le_left _ _).trans ((hj _ (Finset.mem_univ _)).trans_eq (dist_comm _ _))
      have h2 : b ≤ dist (p ⟨i, hi⟩) xh :=
        (min_le_left _ _).trans ((hk₀ _ (Finset.mem_univ _)).trans_eq (dist_comm _ _))
      change (L : ℝ) * max (min 0 (dist (p ⟨i, hi⟩) xh - b)) (a - dist (p ⟨i, hi⟩) x) = 0
      rw [min_eq_left (by linarith), max_eq_left (by linarith), mul_zero]
    have key : f x ≤ f xh + L * ε := by
      have h := hqr f hf x
      rwa [observations_eq_of_forall_lt q hfp] at h
    have hfx : f x = L * a := by
      change (L : ℝ) * max (min 0 (dist x xh - b)) (a - dist x x) = L * a
      rw [dist_self, sub_zero, min_eq_left (by linarith), max_eq_right ha0]
    have hfxh : f xh = -(L * b) := by
      change (L : ℝ) * max (min 0 (dist xh xh - b)) (a - dist xh x) = -(L * b)
      rw [dist_self, zero_sub, dist_comm xh x, min_eq_right (by linarith),
        max_eq_left (by linarith), mul_neg]
    have hab : (ε : ℝ) < a + b := by
      rcases le_or_gt D (dist x (p j)) with hD | hD
      · have ha : a = D := min_eq_right hD
        have h := hxt k₀
        simp only [t, ↓reduceIte] at h
        linarith
      · have ha : a = dist x (p j) := min_eq_left hD.le
        by_cases hjk : j = k₀
        · subst hjk
          have htri : D ≤ dist x (p j) + dist xh (p j) := by
            rw [dist_comm xh]
            exact dist_triangle _ _ _
          have hb : b = D - a := min_eq_right (by linarith)
          have h := hxt j
          simp only [t, ↓reduceIte] at h
          linarith
        · have h := hxt j
          simp only [t, hjk, ↓reduceIte] at h
          linarith
    rw [hfx, hfxh] at key
    have hL' : (0 : ℝ) < L := hL
    nlinarith
  calc Metric.coveringNumber ε univ ≤ (range t).encard :=
        hcov.coveringNumber_le_encard (subset_univ _)
    _ ≤ (univ : Set (Fin n)).encard := by
        rw [← image_univ]
        exact encard_image_le t univ
    _ = n := by simp

/-- **The evaluations needed to maximize Lipschitz functions.** Let $X$ be a nonempty
pseudometric space, $L > 0$ a real number, $n \ge 1$ an integer and $\varepsilon \ge 0$ a real
number. A deterministic adaptive algorithm with $n$ evaluations is a pair of maps $q$ and $r$
from the finite lists of real numbers to $X$. On a function $f : X \to \mathbb{R}$ it evaluates
$f$ at the points $x_1 = q()$ and $x_{k+1} = q(f(x_1), \dots, f(x_k))$ for $k < n$, and
recommends the point $r(f(x_1), \dots, f(x_n))$. The following statements are equivalent.

1. There is a deterministic adaptive algorithm with $n$ evaluations such that, for every
   function $f : X \to \mathbb{R}$ with $|f(x) - f(y)| \le L\, d(x, y)$ for all $x, y$, the
   recommended point $\hat x$ satisfies $f(x) \le f(\hat x) + L \varepsilon$ for every $x \in X$.
2. There are points $c_1, \dots, c_n$ of $X$ such that, for every such $f$ and every $i$ with
   $f(c_j) \le f(c_i)$ for all $j$, $f(x) \le f(c_i) + L \varepsilon$ for every $x \in X$.
3. There are $n$ points of $X$ such that every point of $X$ lies at distance at most
   $\varepsilon$ from one of them, that is, the covering number of $X$ at radius $\varepsilon$
   is at most $n$.

Source: derived here. For the unit cube with the maximum norm, the bound of a uniform grid and a
lower bound on the number of evaluations of every method are in Y. Nesterov, *Introductory Lectures
on Convex Optimization: A Basic Course*, Kluwer Academic Publishers, 2004 (not read; unverified).
Background: R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
Optimization and Planning*, Foundations and Trends in Machine Learning, 2014 (not read; unverified).
-/
theorem tfae_lipschitz_maximization [Nonempty X] {L : ℝ≥0} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0)
    (ε : ℝ≥0) :
    List.TFAE
      [∃ q r : List ℝ → X, ∀ f : X → ℝ, LipschitzWith L f → ∀ x,
          f x ≤ f (r (observations q f n)) + L * ε,
        ∃ c : Fin n → X, ∀ f : X → ℝ, LipschitzWith L f → ∀ i, (∀ j, f (c j) ≤ f (c i)) →
          ∀ x, f x ≤ f (c i) + L * ε,
        Metric.coveringNumber ε (univ : Set X) ≤ n] := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  tfae_have 3 → 2 := fun h => by
    obtain ⟨c, hc⟩ := exists_fin_cover h
    refine ⟨c, fun f hf i hi x => ?_⟩
    obtain ⟨j, hj⟩ := hc x
    exact (le_add_of_dist_le hf hj).trans (by linarith [hi j])
  tfae_have 2 → 1 := fun ⟨c, hc⟩ => by
    set c' : ℕ → X := fun m => if h : m < n then c ⟨m, h⟩ else c ⟨0, hn0⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
    refine ⟨fun l => c' l.length, fun l => c (Classical.choose
      (Finset.exists_max_image Finset.univ (fun j : Fin n => l.getD j 0) hne)), fun f hf x => ?_⟩
    set l := observations (fun l => c' l.length) f n
    have hl : ∀ j : Fin n, l.getD j 0 = f (c j) := fun j => by
      simp [l, observations_nonadaptive, c']
    obtain ⟨-, hmax⟩ := Classical.choose_spec
      (Finset.exists_max_image Finset.univ (fun j : Fin n => l.getD j 0) hne)
    refine hc f hf _ (fun j => ?_) x
    rw [← hl, ← hl]
    exact hmax j (Finset.mem_univ j)
  tfae_have 1 → 3 := fun ⟨_, _, hqr⟩ => coveringNumber_le_of_algorithm hL hn hqr
  tfae_finish

end LipschitzMaximization
