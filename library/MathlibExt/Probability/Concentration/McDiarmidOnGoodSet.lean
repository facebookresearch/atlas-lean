/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.Concentration.McDiarmidPi

/-!
# Bounded differences that hold on a good set only

A score computed from independent data changes little when one data point is replaced, except
on rare data sets, for example when one reward is huge. The bounded-differences inequality asks
for small changes everywhere. What is left of it when the changes are small only on a set of
large probability?

The coordinates $x_0, \dots, x_{n-1}$ are independent, each drawn once from its law $\mu_i$ on
a countable set, and $P$ is their product law. A set $G$ of points has $P(G) > 0$ and
$p = P(G^c)$; the weights are $c_i \ge 0$, with $C = \sum_i c_i$ and $D = \sum_i c_i^2$, and
$d(x, y) = \sum_{i : x_i \ne y_i} c_i$. A function $f$ satisfies $|f(x) - f(y)| \le d(x, y)$ for
all $x, y \in G$, and $m = \mathbb E[f \mid G]$ is its conditional mean given $G$.

* `weightedHamming c x y`: the weighted distance $d(x, y)$.
* `extension f G c x`: $g(x) = \inf_{y \in G} (f(y) + d(x, y))$, read as $0$ when $G$ is empty.
* `extension_eq_and_bounded_differences`: for any sets $\Omega_i$ and any $G$, under the
  condition on $G$, $g = f$ on $G$ and $g$ changes by at most $c_i$ when only the coordinate $i$
  changes, at every point.
* `extension_spec`: under the condition on $G$ and for $P(G) > 0$, $|\mathbb E g - m| \le pC$.
* `tail_bounds`: for $P(G) > 0$ and $\varepsilon \ge pC$, with
  $B = \exp(-2(\varepsilon - pC)^2/D)$ and $x/0 = 0$, $P(f \ge m + \varepsilon) \le p + B$,
  $P(f \le m - \varepsilon) \le p + B$ and $P(|f - m| \ge \varepsilon) \le p + 2B$.
* `pairs_of_single_changes`: if any two distinct points of $G$ are joined inside $G$ by steps
  that each set one coordinate to its value at the end point, the bound $c_i$ on single changes
  inside $G$ gives the condition on all pairs of $G$.
* `single_changes_not_enough`: for two fair coins and $G = \{(0, 0), (1, 1)\}$ every single
  change inside $G$ is trivial, yet $f = 0$ at $(0, 0)$ and $f = 100$ elsewhere has
  $P(f \ge m + 50) = 3/4$, above $p + B = 1/2 + e^{-2401}$ for the weights $(1, 1)$.
* `rare_large_values`: for real functions $X_i$, each of the coordinate $i$ only, $b > 0$, $n \ge 1$
  and $G = \{|X_i| \le b \text{ for every } i\}$ with $P(G) > 0$, the mean $\bar X$ satisfies
  $P(\bar X \ge m + \varepsilon) \le p + \exp(-n(\varepsilon - 2bp)^2/(2b^2))$ for
  $\varepsilon \ge 2bp$, with $p \le \sum_i P(|X_i| > b)$ and
  $m = \frac1n \sum_i \mathbb E[X_i \mid |X_i| \le b]$.

**Reading.** Under the condition on $G$ and for $P(G) > 0$, the rare points outside $G$ cost their
probability $p$ in the tail, and the extension satisfies $|\mathbb E g - m| \le pC$. The centre is
the conditional mean on $G$, not $\mathbb E f$: nothing is assumed about $f$ outside $G$, and in a
test with one fair coin $m = 0$ while $\mathbb E f = 500000$. For the mean of $n \ge 1$ independent
variables, each a function of one coordinate, that are bounded by $b > 0$ except with total
probability $p < 1$, the tail above the conditional mean by $\varepsilon \ge 2bp$ is at most $p$
plus the bound for variables with values in $[-b, b]$ at $\varepsilon - 2bp$.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
  Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989, 148–188 (not read;
  unverified).
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
  Press, 2019, §2.2 (the bounded differences inequality) (not read; unverified).
* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009, Chapter 1.
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1 (not read;
  unverified).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963); numbering of the preprint, Institute of Statistics Mimeo Series No. 326,
  University of North Carolina at Chapel Hill (1962), Theorem 2, inequality (2.10), which is stated
  there for the upper tail of a sum of independent random variables with values in bounded
  intervals, together with the remark at (1.4) that the two-sided bound follows (not read;
  unverified).
* R. Combes, *An extension of McDiarmid's inequality*, arXiv:1511.05240 (2015), Section 3.2, pp.
  3–4, Proposition 2 and its proof: the bounded-differences inequality for functions whose
  differences are bounded on a set of high probability, through the weighted distance and the
  extension used here.
* E. J. McShane, *Extension of range of functions*, Bulletin of the American Mathematical Society 40
  (1934): the extension of a function by an infimum of this kind.
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.McDiarmidOnGoodSet

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ProbabilityTheory

variable {n : ℕ} {Ω : Fin n → Type*}

/-- **For weights $c_0, \dots, c_{n-1} \ge 0$ and two points $x$ and $y$ of a product of $n$ sets,
the weighted distance is the sum of the weights $c_i$ over the coordinates $i$ where $x$ and $y$
differ.** For weights $c_0, \dots, c_{n-1} \ge 0$ and points $x, y \in \prod_{i<n} \Omega_i$,

$$d(x, y) = \sum_{i < n,\ x_i \ne y_i} c_i.$$

Source: the weighted distance $d_c$ of R. Combes, *An extension of McDiarmid's inequality*,
arXiv:1511.05240 (2015), Section 3.2, pp. 3–4. -/
noncomputable def weightedHamming (c : Fin n → ℝ≥0) (x y : ∀ k, Ω k) : ℝ :=
  ∑ k, Set.indicator {j | x j ≠ y j} (fun j => (c j : ℝ)) k

/-- **For a real function $f$ on a product of $n$ sets, a set $G$ of points and weights
$c_0, \dots, c_{n-1} \ge 0$, the extension at $x$ is the infimum over $y \in G$ of $f(y)$ plus the
weighted distance from $x$ to $y$.** For $f : \prod_{i<n} \Omega_i \to \mathbb R$, a set $G$ of
points, weights $c_i \ge 0$ and $d(x, y) = \sum_{i : x_i \ne y_i} c_i$,

$$g(x) = \inf_{y \in G} \big(f(y) + d(x, y)\big),$$

read as $0$ when $G$ is empty and when the values are not bounded below.

Source: the extension $g$ of R. Combes, *An extension of McDiarmid's inequality*, arXiv:1511.05240
(2015), Section 3.2, pp. 3–4, after E. J. McShane, *Extension of range of functions*, Bulletin of
the American Mathematical Society 40 (1934). -/
noncomputable def extension (f : (∀ k, Ω k) → ℝ) (G : Set (∀ k, Ω k)) (c : Fin n → ℝ≥0)
    (x : ∀ k, Ω k) : ℝ :=
  ⨅ y : G, (f y + weightedHamming c x y)


/-! ### The weighted distance -/

-- The weighted distance is nonnegative.
private theorem weightedHamming_nonneg (c : Fin n → ℝ≥0) (x y : ∀ i, Ω i) :
    0 ≤ weightedHamming c x y :=
  sum_nonneg fun j _ => Set.indicator_nonneg (fun k _ => (c k).2) j

-- The weighted distance from a point to itself is `0`.
private theorem weightedHamming_self (c : Fin n → ℝ≥0) (x : ∀ i, Ω i) :
    weightedHamming c x x = 0 := by
  simp [weightedHamming]

-- The weighted distance is at most the sum of the weights.
private theorem weightedHamming_le (c : Fin n → ℝ≥0) (x y : ∀ i, Ω i) :
    weightedHamming c x y ≤ ∑ i, (c i : ℝ) :=
  sum_le_sum fun j _ => Set.indicator_le_self' (fun k _ => (c k).2) j

-- Changing the coordinate `i` changes the weighted distance by at most `c i`.
private theorem weightedHamming_update_le (c : Fin n → ℝ≥0) (x y : ∀ i, Ω i) (i : Fin n)
    (a : Ω i) : weightedHamming c (Function.update x i a) y ≤ weightedHamming c x y + c i := by
  have h : ∀ j, Set.indicator {k | Function.update x i a k ≠ y k} (fun k => (c k : ℝ)) j ≤
      Set.indicator {k | x k ≠ y k} (fun k => (c k : ℝ)) j + if j = i then (c i : ℝ) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
      have h1 := Set.indicator_le_self' (s := {k | Function.update x j a k ≠ y k})
        (fun k _ => (c k).2) j
      have h2 := Set.indicator_nonneg (s := {k | x k ≠ y k}) (fun k _ => (c k).2) j
      exact h1.trans (le_add_of_nonneg_left h2)
    · rw [ite_eq_right_iff.2 (fun h => absurd h hj), add_zero]
      have e : (Function.update x i a j ≠ y j) ↔ (x j ≠ y j) := by
        rw [Function.update_of_ne hj]
      by_cases hxy : x j ≠ y j
      · rw [Set.indicator_of_mem (show j ∈ {k | Function.update x i a k ≠ y k} from e.2 hxy),
          Set.indicator_of_mem (show j ∈ {k | x k ≠ y k} from hxy)]
      · rw [Set.indicator_of_notMem
            (show j ∉ {k | Function.update x i a k ≠ y k} from fun h => hxy (e.1 h)),
          Set.indicator_of_notMem (show j ∉ {k | x k ≠ y k} from hxy)]
  calc weightedHamming c (Function.update x i a) y
      ≤ ∑ j, (Set.indicator {k | x k ≠ y k} (fun k => (c k : ℝ)) j +
          if j = i then (c i : ℝ) else 0) := sum_le_sum fun j _ => h j
    _ = weightedHamming c x y + c i := by
        rw [sum_add_distrib, sum_ite_eq' univ i, ite_eq_left_iff.2 (fun h => absurd (mem_univ i) h)]
        rfl

-- Setting a coordinate where `x` and `y` differ to the value of `y` lowers the distance by `c i`.
private theorem weightedHamming_update_eq (c : Fin n → ℝ≥0) (x y : ∀ i, Ω i) {i : Fin n}
    (hi : x i ≠ y i) :
    weightedHamming c x y = weightedHamming c (Function.update x i (y i)) y + c i := by
  have h : ∀ j, Set.indicator {k | x k ≠ y k} (fun k => (c k : ℝ)) j =
      Set.indicator {k | Function.update x i (y i) k ≠ y k} (fun k => (c k : ℝ)) j +
        if j = i then (c i : ℝ) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left_iff.2 (fun h => absurd rfl h),
        Set.indicator_of_mem (show j ∈ {k | x k ≠ y k} from hi),
        Set.indicator_of_notMem (show j ∉ {k | Function.update x j (y j) k ≠ y k} by simp),
        zero_add]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hj), add_zero]
      have e : (Function.update x i (y i) j ≠ y j) ↔ (x j ≠ y j) := by
        rw [Function.update_of_ne hj]
      by_cases hxy : x j ≠ y j
      · rw [Set.indicator_of_mem (show j ∈ {k | x k ≠ y k} from hxy),
          Set.indicator_of_mem (show j ∈ {k | Function.update x i (y i) k ≠ y k} from e.2 hxy)]
      · rw [Set.indicator_of_notMem (show j ∉ {k | x k ≠ y k} from hxy),
          Set.indicator_of_notMem
            (show j ∉ {k | Function.update x i (y i) k ≠ y k} from fun h => hxy (e.1 h))]
  unfold weightedHamming
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, sum_ite_eq' univ i,
    ite_eq_left_iff.2 (fun h => absurd (mem_univ i) h)]

/-! ### The extension -/

-- The values whose infimum is the extension are bounded below when `f` satisfies the condition.
private theorem bddBelow_values {f : (∀ i, Ω i) → ℝ} {G : Set (∀ i, Ω i)} {c : Fin n → ℝ≥0}
    (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y) {y₀ : ∀ i, Ω i}
    (hy₀ : y₀ ∈ G) (x : ∀ i, Ω i) :
    BddBelow (Set.range fun y : G => f y + weightedHamming c x y) := by
  refine ⟨f y₀ - ∑ i, (c i : ℝ), ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := hf y₀ hy₀ y y.2
  have h2 := weightedHamming_le c y₀ y
  have h3 := weightedHamming_nonneg c x y
  have h4 := le_abs_self (f y₀ - f y)
  simp only
  linarith

-- The extension is at most `f y + d(x, y)` for `y ∈ G`.
private theorem extension_le {f : (∀ i, Ω i) → ℝ} {G : Set (∀ i, Ω i)} {c : Fin n → ℝ≥0}
    (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y) (x : ∀ i, Ω i) {y : ∀ i, Ω i}
    (hy : y ∈ G) : extension f G c x ≤ f y + weightedHamming c x y :=
  ciInf_le (bddBelow_values hf hy x) ⟨y, hy⟩

-- The extension is at least every lower bound of the values.
private theorem le_extension {f : (∀ i, Ω i) → ℝ} {G : Set (∀ i, Ω i)} {c : Fin n → ℝ≥0}
    (hG : G.Nonempty) (x : ∀ i, Ω i) {t : ℝ} (ht : ∀ y ∈ G, t ≤ f y + weightedHamming c x y) :
    t ≤ extension f G c x := by
  have : Nonempty G := hG.to_subtype
  exact le_ciInf fun y => ht y y.2

/-- **For weights $c_0, \dots, c_{n-1} \ge 0$, a set $G$ in a product of $n$ sets and a real
function $f$ with $|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} c_i$ for all $x, y \in G$, the extension
$g$ equals $f$ on $G$ and changes by at most $c_i$ when only the coordinate $i$ changes, at every
point.** Let $\Omega_0, \dots, \Omega_{n-1}$ be any sets, let $c_0, \dots, c_{n-1} \ge 0$, let
$d(x, y) = \sum_{i : x_i \ne y_i} c_i$, let $f : \prod_{i<n} \Omega_i \to \mathbb R$ and $G$ a set
of points with $|f(x) - f(y)| \le d(x, y)$ for all $x, y \in G$, and let
$g(x) = \inf_{y \in G}(f(y) + d(x, y))$, read as $0$ when $G$ is empty. Then:

1. $g(x) = f(x)$ for every $x \in G$;
2. $|g(x') - g(x)| \le c_i$ for all points $x$ and $x'$ that differ only in the coordinate $i$.

Source: R. Combes, *An extension of McDiarmid's inequality*, arXiv:1511.05240 (2015), Section 3.2,
pp. 3–4: the extension equals $f$ on $G$ and is $1$-Lipschitz for the weighted distance, which gives
item 2; the construction is that of E. J. McShane, *Extension of range of functions*, Bulletin of
the American Mathematical Society 40 (1934). -/
theorem extension_eq_and_bounded_differences {f : (∀ k, Ω k) → ℝ} {G : Set (∀ k, Ω k)}
    {c : Fin n → ℝ≥0} (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y) :
    (∀ x ∈ G, extension f G c x = f x) ∧
      (∀ x k a, |extension f G c (Function.update x k a) - extension f G c x| ≤ c k) := by
  rcases G.eq_empty_or_nonempty with hG | hG
  · subst hG
    refine ⟨fun x hx => absurd hx (Set.notMem_empty x), fun x i a => ?_⟩
    simp only [extension, Real.iInf_of_isEmpty, sub_self, abs_zero]
    exact (c i).2
  refine ⟨fun x hx => le_antisymm ?_ ?_, fun x i a => ?_⟩
  · have := extension_le hf x hx
    rwa [weightedHamming_self, add_zero] at this
  · refine le_extension hG x fun y hy => ?_
    have h1 := hf x hx y hy
    have h2 := le_abs_self (f x - f y)
    linarith
  · -- one direction for every pair of points that differ only at `i`
    have key : ∀ u : ∀ i, Ω i, ∀ b : Ω i,
        extension f G c (Function.update u i b) ≤ extension f G c u + c i := fun u b => by
      have : extension f G c (Function.update u i b) - c i ≤ extension f G c u := by
        refine le_extension hG u fun y hy => ?_
        have h1 := extension_le hf (Function.update u i b) hy
        have h2 := weightedHamming_update_le c u y i b
        linarith
      linarith
    have h1 := key x a
    have h2 := key (Function.update x i a) (x i)
    rw [Function.update_idem, Function.update_eq_self] at h2
    rw [abs_le]
    constructor <;> linarith

/-- **For weights $c_i \ge 0$, a set $G$ in a product of $n$ sets such that any two distinct points
$x, y \in G$ have a coordinate $i$ with $x_i \ne y_i$ for which $x$ with $x_i$ replaced by $y_i$ is
in $G$, and a real function $f$ that changes by at most $c_i$ when only the coordinate $i$ changes
inside $G$, $|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} c_i$ for all $x, y \in G$.** Let
$c_0, \dots, c_{n-1} \ge 0$ and let $G$ be a set of points of $\prod_{i<n} \Omega_i$ such that for
all distinct $x, y \in G$ there is a coordinate $i$ with $x_i \ne y_i$ for which the point $x'$ with
$x'_i = y_i$ and $x'_j = x_j$ for $j \ne i$ is in $G$. Let $f : \prod_{i<n} \Omega_i \to \mathbb R$
satisfy $|f(x') - f(x)| \le c_i$ whenever $x \in G$, $x' \in G$ and $x'$ differs from $x$ only in
the coordinate $i$. Then $|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} c_i$ for all $x, y \in G$.

Source: derived here. -/
theorem pairs_of_single_changes {f : (∀ k, Ω k) → ℝ} {G : Set (∀ k, Ω k)} {c : Fin n → ℝ≥0}
    (hstep : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ∃ k, x k ≠ y k ∧ Function.update x k (y k) ∈ G)
    (hf : ∀ x ∈ G, ∀ k a, Function.update x k a ∈ G →
      |f (Function.update x k a) - f x| ≤ c k) :
    ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y := by
  classical
  -- induction on the number of coordinates where the two points differ
  suffices h : ∀ k : ℕ, ∀ x ∈ G, ∀ y ∈ G, (univ.filter fun j => x j ≠ y j).card ≤ k →
      |f x - f y| ≤ weightedHamming c x y from fun x hx y hy => h _ x hx y hy le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx y hy hk
    have hxy : x = y := by
      funext j
      by_contra hne
      have hmem : j ∈ univ.filter fun j => x j ≠ y j := by simp [hne]
      have := Finset.card_pos.2 ⟨j, hmem⟩
      omega
    subst hxy
    rw [sub_self, abs_zero]
    exact weightedHamming_nonneg c x x
  | succ k ih =>
    intro x hx y hy hk
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, abs_zero]
      exact weightedHamming_nonneg c x x
    obtain ⟨i, hi, hx'⟩ := hstep x hx y hy hxy
    have hsub : (univ.filter fun j => Function.update x i (y i) j ≠ y j) ⊂
        (univ.filter fun j => x j ≠ y j) := by
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i, ?_, ?_⟩
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_cases hji : j = i
        · subst hji
          simp at hj
        · rwa [Function.update_of_ne hji] at hj
      · simp [hi]
      · simp
    have hk' := Finset.card_lt_card hsub
    have h1 := ih _ hx' y hy (by omega)
    have h2 := hf x hx i (y i) hx'
    rw [abs_sub_comm] at h2
    calc |f x - f y| ≤ |f x - f (Function.update x i (y i))| +
          |f (Function.update x i (y i)) - f y| := abs_sub_le _ _ _
      _ ≤ c i + weightedHamming c (Function.update x i (y i)) y := add_le_add h2 h1
      _ = weightedHamming c x y := by rw [weightedHamming_update_eq c x y hi]; ring

variable [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)]
  [∀ i, MeasurableSingletonClass (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **For independent coordinates with countably many values, weights $c_i \ge 0$, a set $G$ with
$P(G) > 0$ and a real function $f$ with $|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} c_i$ for all
$x, y \in G$, the mean of the extension $g$ differs from $\mathbb E[f \mid G]$ by at most
$P(G^c) \sum_i c_i$.** Let each $\Omega_i$, $i < n$, be countable with every singleton measurable,
let $\mu_i$ be a probability measure on $\Omega_i$ and $P$ the product of the $\mu_i$. Let
$c_0, \dots, c_{n-1} \ge 0$, let $d(x, y) = \sum_{i : x_i \ne y_i} c_i$, let $G$ be a set of points
with $P(G) > 0$ and $f : \prod_{i<n} \Omega_i \to \mathbb R$ with $|f(x) - f(y)| \le d(x, y)$ for
all $x, y \in G$, and let $g(x) = \inf_{y \in G}(f(y) + d(x, y))$. Then

$$\big|\mathbb E_P[g] - \mathbb E_P[f \mid G]\big| \le P(G^c) \sum_i c_i.$$

Source: the bound $\mathbb E_P[g] \le \mathbb E_P[f \mid G] + P(G^c) \sum_i c_i$ is in R. Combes,
*An extension of McDiarmid's inequality*, arXiv:1511.05240 (2015), Section 3.2, pp. 3–4. Derived
here: the bound $\mathbb E_P[g] \ge \mathbb E_P[f \mid G] - P(G^c) \sum_i c_i$, with its proof. -/
theorem extension_spec {f : (∀ k, Ω k) → ℝ} {G : Set (∀ k, Ω k)} {c : Fin n → ℝ≥0}
    (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y)
    (hG : 0 < (Measure.pi μ).real G) :
    |∫ x, extension f G c x ∂Measure.pi μ - ∫ x, f x ∂(Measure.pi μ)[|G]| ≤
      (Measure.pi μ).real Gᶜ * ∑ k, (c k : ℝ) := by
  obtain ⟨h1, h2⟩ := extension_eq_and_bounded_differences hf
  set P := Measure.pi μ with hP
  set g := extension f G c with hgdef
  set C := ∑ i, (c i : ℝ) with hC
  have hGm : MeasurableSet G := G.to_countable.measurableSet
  have hG0 : P G ≠ 0 := fun h => by simp [Measure.real, h] at hG
  have : IsProbabilityMeasure P[|G] := cond_isProbabilityMeasure hG0
  -- the extension takes values in an interval of length `C`
  have hgg : ∀ x y, |g x - g y| ≤ C := fun x y =>
    abs_sub_le_sum_of_bounded_differences (c := fun i => (c i : ℝ)) h2 x y
  obtain ⟨x₀⟩ : Nonempty (∀ i, Ω i) := P.nonempty_of_neZero
  have hgm : Measurable g := measurable_of_countable g
  have hgb : ∀ x, ‖g x‖ ≤ |g x₀| + C := fun x => by
    rw [Real.norm_eq_abs]
    have h := hgg x x₀
    have h' := abs_sub_abs_le_abs_sub (g x) (g x₀)
    linarith
  have hgi : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable _ (Filter.Eventually.of_forall hgb)
  have hgi' : Integrable g P[|G] :=
    Integrable.of_bound hgm.aestronglyMeasurable _ (Filter.Eventually.of_forall hgb)
  -- under the conditional law, `f = g` almost surely
  have hae : ∀ᵐ x ∂P[|G], x ∈ G := by
    rw [ae_iff]
    have e : {x | ¬x ∈ G} = Gᶜ := rfl
    rw [e, cond_apply hGm, Set.inter_compl_self, measure_empty, mul_zero]
  have hm : ∫ x, f x ∂P[|G] = ∫ x, g x ∂P[|G] :=
    integral_congr_ae (hae.mono fun x hx => (h1 x hx).symm)
  rw [hm]
  set m := ∫ x, g x ∂P[|G] with hmdef
  -- every value of `g` is within `C` of `m`
  have hgm_le : ∀ x, |g x - m| ≤ C := fun x => by
    have hlo : g x - C ≤ m := by
      have h := integral_mono (integrable_const (g x - C)) hgi' fun y => by
        have := abs_le.1 (hgg x y)
        linarith
      simpa using h
    have hhi : m ≤ g x + C := by
      have h := integral_mono hgi' (integrable_const (g x + C)) fun y => by
        have := abs_le.1 (hgg x y)
        linarith
      simpa using h
    rw [abs_le]
    constructor <;> linarith
  -- the integral of `g - m` over `G` is `0`
  have hcond : m = (P.real G)⁻¹ * ∫ x in G, g x ∂P := by
    rw [hmdef, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    rfl
  have hGint : ∫ x in G, (g x - m) ∂P = 0 := by
    rw [integral_sub hgi.integrableOn (integrable_const m), setIntegral_const, smul_eq_mul]
    have e : ∫ x in G, g x ∂P = P.real G * m := by
      rw [hcond]
      field_simp
    rw [e]
    ring
  have hsplit : ∫ x, g x ∂P - m = ∫ x in Gᶜ, (g x - m) ∂P := by
    have h := integral_add_compl hGm (hgi.sub (integrable_const m))
    simp only [Pi.sub_apply] at h
    rw [hGint, zero_add, integral_sub hgi (integrable_const m), integral_const, probReal_univ,
      one_smul] at h
    exact h.symm
  rw [hsplit]
  calc |∫ x in Gᶜ, (g x - m) ∂P| = ‖∫ x in Gᶜ, (g x - m) ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * P.real Gᶜ := norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        fun x _ => by rw [Real.norm_eq_abs]; exact hgm_le x
    _ = P.real Gᶜ * C := mul_comm _ _

/-- **For independent coordinates with countably many values, weights $c_i \ge 0$, a set $G$ with
$P(G) > 0$ and a real function $f$ with $|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} c_i$ for all
$x, y \in G$, every $\varepsilon \ge pC$ gives $P(f \ge m + \varepsilon) \le p + B$,
$P(f \le m - \varepsilon) \le p + B$ and $P(|f - m| \ge \varepsilon) \le p + 2B$, where
$m = \mathbb E[f \mid G]$, $p = P(G^c)$, $C = \sum_i c_i$ and
$B = \exp(-2(\varepsilon - pC)^2/\sum_i c_i^2)$.** Let each $\Omega_i$, $i < n$, be countable with
every singleton measurable, let $\mu_i$ be a probability measure on $\Omega_i$ and $P$ the product
of the $\mu_i$. Let $c_0, \dots, c_{n-1} \ge 0$, let $G$ be a set of points with $P(G) > 0$ and
$f : \prod_{i<n} \Omega_i \to \mathbb R$ with $|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} c_i$ for all
$x, y \in G$; nothing is assumed about $f$ outside $G$. Let $m = \mathbb E_P[f \mid G]$,
$p = P(G^c)$, $C = \sum_i c_i$, $\varepsilon \ge pC$ and
$B = \exp(-2(\varepsilon - pC)^2/\sum_i c_i^2)$, with $x/0 = 0$. Then:

1. $P(f \ge m + \varepsilon) \le p + B$;
2. $P(f \le m - \varepsilon) \le p + B$;
3. $P(|f - m| \ge \varepsilon) \le p + 2B$.

Source: item 1 is Proposition 2 of R. Combes, *An extension of McDiarmid's inequality*,
arXiv:1511.05240 (2015), Section 3.2, pp. 3–4, with the deviation $\varepsilon - pC$, and items 2
and 3 follow by the same argument. For $G$ the whole space, where $p = 0$ and $m = \mathbb E_P[f]$,
items 1 to 3 are the bounded-differences inequality, cited as: C. McDiarmid, *On the method of
bounded differences*, Surveys in Combinatorics 1989, London Mathematical Society Lecture Note Series
141, Cambridge University Press, 1989, 148–188 (not read; unverified); M. J. Wainwright,
*High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University Press, 2019, §2.2
(the bounded differences inequality) (not read; unverified); for finitely many values of each
coordinate also as: C. McDiarmid, *On the method of bounded differences* (1989) (not read;
unverified); D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of
Randomized Algorithms*, Cambridge University Press, 2009, Chapter 1 (not read; unverified); and for
finitely many values and identically distributed coordinates, item 1 also as: C. McDiarmid, Surveys
in Combinatorics 1989, 148-188, DOI 10.1017/CBO9781107359949.008 (not read; unverified). For $G$ the
whole space and $f$ the average $\frac1n \sum_i Z_i$ of functions $Z_i$ of the coordinate $i$ alone
with values in $[a, b]$, so that $c_i = (b - a)/n$ and $B = \exp(-2n\varepsilon^2/(b - a)^2)$, item
1 is also cited as: F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section
1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$) and the first bullet after Corollary 1.1 (the
range $[a, b]$) (not read; unverified); W. Hoeffding, *Probability inequalities for sums of bounded
random variables*, Journal of the American Statistical Association 58 (1963), Theorem 2; item 2 as:
W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
American Statistical Association 58 (1963), Theorem 2, applied to $-Z_i$ (not read; unverified); F.
Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, proof of Corollary
1.1 (not read; unverified); and item 3 as: F. Bach, *Learning Theory from First Principles*, MIT
Press (2024), Section 1.2.1, Corollary 1.1 (stated for $Z_i \in [0, 1]$) and the first bullet after
it (the range $[a, b]$) (not read; unverified). For $G$ the whole space, coordinates with the same
law and $f(x) = \sum_{i \in S} h(x_i)$ for a set $S$ of coordinates and a function $h$ with values
in $[a, b]$, so that $c_i = b - a$ for $i \in S$ and $c_i = 0$ for the other $i$, item 3 is also
cited as: W. Hoeffding, "Probability inequalities for sums of bounded random variables", J. Amer.
Statist. Assoc. 58 (1963); numbering of the preprint, Institute of Statistics Mimeo Series No. 326,
University of North Carolina at Chapel Hill (1962), Theorem 2, inequality (2.10), which is stated
there for the upper tail of a sum of independent random variables with values in bounded intervals,
together with the remark at (1.4) that the two-sided bound follows (not read; unverified). -/
theorem tail_bounds {f : (∀ k, Ω k) → ℝ} {G : Set (∀ k, Ω k)} {c : Fin n → ℝ≥0}
    (hG : 0 < (Measure.pi μ).real G)
    (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y) {ε : ℝ}
    (hε : (Measure.pi μ).real Gᶜ * ∑ k, (c k : ℝ) ≤ ε) :
    let P := Measure.pi μ
    let p := P.real Gᶜ
    let m := ∫ y, f y ∂P[|G]
    let B := exp (-2 * (ε - p * ∑ k, (c k : ℝ)) ^ 2 / ∑ k, (c k : ℝ) ^ 2)
    P.real {x | m + ε ≤ f x} ≤ p + B ∧ P.real {x | f x ≤ m - ε} ≤ p + B ∧
      P.real {x | ε ≤ |f x - m|} ≤ p + 2 * B := by
  intro P p m B
  obtain ⟨h1, h2⟩ := extension_eq_and_bounded_differences hf
  have hmean := abs_le.1 (extension_spec (μ := μ) hf hG)
  set g := extension f G c with hgdef
  have hδ : 0 ≤ ε - p * ∑ i, (c i : ℝ) := by linarith
  have hgm : Measurable g := measurable_of_countable g
  have hup : P.real {x | ε - p * ∑ i, (c i : ℝ) ≤ g x - ∫ y, g y ∂P} ≤ B :=
    measureReal_sub_integral_ge_le_of_bounded_differences (μ := μ) hgm h2 hδ
  have hlow : P.real {x | ε - p * ∑ i, (c i : ℝ) ≤ ∫ y, g y ∂P - g x} ≤ B :=
    measureReal_integral_sub_ge_le_of_bounded_differences (μ := μ) hgm h2 hδ
  refine ⟨?_, ?_, ?_⟩
  · calc P.real {x | m + ε ≤ f x}
        ≤ P.real (Gᶜ ∪ {x | ε - p * ∑ i, (c i : ℝ) ≤ g x - ∫ y, g y ∂P}) := by
          refine measureReal_mono fun x hx => ?_
          by_cases hxG : x ∈ G
          · right
            simp only [Set.mem_ofPred_eq] at hx ⊢
            rw [h1 x hxG]
            linarith
          · exact Or.inl hxG
      _ ≤ p + B := (measureReal_union_le _ _).trans (add_le_add le_rfl hup)
  · calc P.real {x | f x ≤ m - ε}
        ≤ P.real (Gᶜ ∪ {x | ε - p * ∑ i, (c i : ℝ) ≤ ∫ y, g y ∂P - g x}) := by
          refine measureReal_mono fun x hx => ?_
          by_cases hxG : x ∈ G
          · right
            simp only [Set.mem_ofPred_eq] at hx ⊢
            rw [h1 x hxG]
            linarith
          · exact Or.inl hxG
      _ ≤ p + B := (measureReal_union_le _ _).trans (add_le_add le_rfl hlow)
  · calc P.real {x | ε ≤ |f x - m|}
        ≤ P.real (Gᶜ ∪ ({x | ε - p * ∑ i, (c i : ℝ) ≤ g x - ∫ y, g y ∂P} ∪
            {x | ε - p * ∑ i, (c i : ℝ) ≤ ∫ y, g y ∂P - g x})) := by
          refine measureReal_mono fun x hx => ?_
          by_cases hxG : x ∈ G
          · right
            simp only [Set.mem_ofPred_eq] at hx
            rw [← h1 x hxG] at hx
            rcases le_abs'.1 hx with h | h
            · right
              simp only [Set.mem_ofPred_eq]
              linarith
            · left
              simp only [Set.mem_ofPred_eq]
              linarith
          · exact Or.inl hxG
      _ ≤ p + (B + B) := (measureReal_union_le _ _).trans
          (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hup hlow)))
      _ = p + 2 * B := by ring

/-- **For two independent fair coins, the set $G = \{(0, 0), (1, 1)\}$, the weights $(1, 1)$ and
$f = 0$ at $(0, 0)$ and $f = 100$ at the other three points, every single change inside $G$ is
trivial, $P(G^c) = 1/2$, $\mathbb E[f \mid G] = 50$ and $P(f \ge \mathbb E[f \mid G] + 50) = 3/4$,
which is larger than $P(G^c) + \exp(-2(50 - P(G^c) \cdot 2)^2/2) = 1/2 + e^{-2401}$.** Let $\nu$ be
a probability measure on $\{0, 1\}$ with $\nu(\{0\}) = \nu(\{1\})$, let $P = \nu \otimes \nu$ on
$\{0, 1\}^2$, $G = \{x : x_0 = x_1\}$, $c = (1, 1)$, $f(0, 0) = 0$ and $f(x) = 100$ for the other
three points $x$. Then:

1. for $x \in G$, a point of $G$ that differs from $x$ in at most one coordinate is $x$ itself;
2. $P(G^c) = 1/2$;
3. $\mathbb E[f \mid G] = 50$;
4. $P(f \ge \mathbb E[f \mid G] + 50) = 3/4$;
5. $P(G^c) + \exp(-2(50 - P(G^c)(c_0 + c_1))^2/(c_0^2 + c_1^2)) < 3/4$.

Source: derived here. -/
theorem single_changes_not_enough (ν : Measure Bool) [IsProbabilityMeasure ν]
    (hν : ν {true} = ν {false}) :
    let G : Set (Fin 2 → Bool) := {x | x 0 = x 1}
    let f : (Fin 2 → Bool) → ℝ := fun x => if x 0 = false ∧ x 1 = false then 0 else 100
    let c : Fin 2 → ℝ≥0 := fun _ => 1
    let P := Measure.pi fun _ : Fin 2 => ν
    (∀ x ∈ G, ∀ k a, Function.update x k a ∈ G → Function.update x k a = x) ∧
      P.real Gᶜ = 1 / 2 ∧ ∫ y, f y ∂P[|G] = 50 ∧
      P.real {x | ∫ y, f y ∂P[|G] + 50 ≤ f x} = 3 / 4 ∧
      P.real Gᶜ + exp (-2 * (50 - P.real Gᶜ * ∑ k, (c k : ℝ)) ^ 2 / ∑ k, (c k : ℝ) ^ 2) <
        3 / 4 := by
  intro G f c P
  -- each side of the coin has mass `1/2`
  have hsum : ν {true} + ν {false} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton false)]
    have e : ({true} ∪ {false} : Set Bool) = Set.univ := by
      ext b
      cases b <;> simp
    rw [e, measure_univ]
  have hhalf : ∀ b : Bool, ν {b} = 2⁻¹ := by
    have h : ν {true} = 2⁻¹ := by
      rw [← hν, ← two_mul] at hsum
      exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
    intro b
    cases b
    · rw [← hν, h]
    · exact h
  -- each point has mass `1/4`
  have hpt : ∀ x : Fin 2 → Bool, P.real {x} = 1 / 4 := fun x => by
    rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two, hhalf, hhalf,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hsum4 : ∀ F : (Fin 2 → Bool) → ℝ,
      ∑ x, F x = F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) :=
    fun F => by
      rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_bool, Fintype.sum_bool]
      rfl
  have hreal : ∀ S : Set (Fin 2 → Bool), P.real S = ∑ x, S.indicator (fun _ => (1 : ℝ) / 4) x :=
    fun S => by
      rw [← integral_indicator_one S.to_countable.measurableSet,
        integral_fintype Integrable.of_finite]
      refine sum_congr rfl fun x _ => ?_
      rw [hpt, smul_eq_mul]
      by_cases hx : x ∈ S <;> simp [hx]
  have hGc : P.real Gᶜ = 1 / 2 := by
    rw [hreal, hsum4]
    simp [G, Set.indicator]
    norm_num
  have hG : P.real G = 1 / 2 := by
    rw [hreal, hsum4]
    simp [G, Set.indicator]
    norm_num
  have hm : ∫ y, f y ∂P[|G] = 50 := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, hG, integral_indicator (Set.to_countable G).measurableSet |>.symm,
      integral_fintype Integrable.of_finite, hsum4]
    simp [G, f, hpt, Set.indicator]
    norm_num
  have hsup : P.real {x | (50 : ℝ) + 50 ≤ f x} = 3 / 4 := by
    rw [hreal, hsum4]
    simp [f, Set.indicator]
    norm_num
  refine ⟨?_, hGc, hm, by rw [hm]; exact hsup, ?_⟩
  · intro x hx i a ha
    revert x i a
    decide
  · have hc1 : ∑ i, (c i : ℝ) = 2 := by simp [c]
    have hc2 : ∑ i, (c i : ℝ) ^ 2 = 2 := by simp [c]
    rw [hGc, hc1, hc2]
    have hexp : exp (-2 * (50 - 1 / 2 * 2) ^ 2 / 2 : ℝ) < 1 / 4 := by
      have e : (-2 * (50 - 1 / 2 * 2) ^ 2 / 2 : ℝ) = -2401 := by norm_num
      rw [e, Real.exp_neg]
      have h := Real.add_one_le_exp (2401 : ℝ)
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith

/-- **For $n \ge 1$ independent coordinates with countably many values, real functions $X_i$ of the
coordinate $i$, $b > 0$ and the set $G$ where $|X_i| \le b$ for every $i$, with $P(G) > 0$, the mean
$\bar X = \frac1n \sum_i X_i$ satisfies
$P(\bar X \ge m + \varepsilon) \le p + \exp(-n(\varepsilon - 2bp)^2/(2b^2))$ for every
$\varepsilon \ge 2bp$, where $p = P(G^c) \le \sum_i P(|X_i| > b)$ and
$m = \mathbb E[\bar X \mid G] = \frac1n \sum_i \mathbb E[X_i \mid |X_i| \le b]$.** Let $n \ge 1$,
let each $\Omega_i$ be countable with every singleton measurable, let $\mu_i$ be a probability
measure on $\Omega_i$ and $P$ the product of the $\mu_i$. Let $X_i : \Omega_i \to \mathbb R$,
$b > 0$, $G = \{x : |X_i(x_i)| \le b \text{ for every } i\}$ with $P(G) > 0$,
$\bar X(x) = \frac1n \sum_i X_i(x_i)$, $p = P(G^c)$, $m = \mathbb E_P[\bar X \mid G]$ and
$\varepsilon \ge 2bp$. Then:

1. $P(\bar X \ge m + \varepsilon) \le p + \exp\big(-n(\varepsilon - 2bp)^2/(2b^2)\big)$;
2. $p \le \sum_i \mu_i(\{a : |X_i(a)| > b\})$;
3. $m = \frac1n \sum_i \mathbb E_{\mu_i}[X_i \mid |X_i| \le b]$.

Source: derived here, except that when $p = 0$, that is when every $|X_i| \le b$ almost surely,
where $m = \mathbb E_P[\bar X]$, item 1 is the inequality for averages of independent variables with
values in $[-b, b]$, cited as: F. Bach, *Learning Theory from First Principles*, MIT Press (2024),
Section 1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$) and the first bullet after Corollary
1.1 (the range $[a, b]$) (not read; unverified); W. Hoeffding, *Probability inequalities for sums of
bounded random variables*, Journal of the American Statistical Association 58 (1963), Theorem 2. -/
theorem rare_large_values (hn : 1 ≤ n) (X : ∀ k, Ω k → ℝ) {b : ℝ} (hb : 0 < b)
    (hG : 0 < (Measure.pi μ).real {x | ∀ k, |X k (x k)| ≤ b}) {ε : ℝ}
    (hε : 2 * b * (Measure.pi μ).real {x | ∀ k, |X k (x k)| ≤ b}ᶜ ≤ ε) :
    let P := Measure.pi μ
    let G := {x : ∀ k, Ω k | ∀ k, |X k (x k)| ≤ b}
    let p := P.real Gᶜ
    let m := ∫ x, (∑ k, X k (x k)) / n ∂P[|G]
    P.real {x | m + ε ≤ (∑ k, X k (x k)) / n} ≤
        p + exp (-(n * (ε - 2 * b * p) ^ 2) / (2 * b ^ 2)) ∧
      p ≤ ∑ k, (μ k).real {a | b < |X k a|} ∧
      m = (∑ k, ∫ a, X k a ∂(μ k)[|{a | |X k a| ≤ b}]) / n := by
  intro P G p m
  change 0 < P.real G at hG
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the weights `2b/n`
  set c : Fin n → ℝ≥0 := fun _ => ⟨2 * b / n, by positivity⟩ with hcdef
  have hc : ∀ i, (c i : ℝ) = 2 * b / n := fun _ => rfl
  have hC : ∑ i, (c i : ℝ) = 2 * b := by
    simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hD : ∑ i, (c i : ℝ) ^ 2 = 4 * b ^ 2 / n := by
    simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  set F : (∀ i, Ω i) → ℝ := fun x => (∑ i, X i (x i)) / n with hFdef
  have hF : ∀ x ∈ G, ∀ y ∈ G, |F x - F y| ≤ weightedHamming c x y := fun x hx y hy => by
    have e : F x - F y = ∑ i, (X i (x i) - X i (y i)) / n := by
      simp only [hFdef, ← sum_div, sum_sub_distrib, sub_div]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases hxy : x i ≠ y i
    · rw [Set.indicator_of_mem (show i ∈ {j | x j ≠ y j} from hxy)]
      simp only [hc]
      rw [abs_div, abs_of_pos hn0]
      gcongr
      have h1 := hx i
      have h2 := hy i
      calc |X i (x i) - X i (y i)| ≤ |X i (x i)| + |X i (y i)| := abs_sub _ _
        _ ≤ 2 * b := by linarith
    · rw [Set.indicator_of_notMem (show i ∉ {j | x j ≠ y j} from hxy)]
      push Not at hxy
      rw [hxy, sub_self, zero_div, abs_zero]
  have hε' : p * ∑ i, (c i : ℝ) ≤ ε := by
    rw [hC]
    linarith
  obtain ⟨ht, -, -⟩ := tail_bounds (μ := μ) (f := F) (G := G) (c := c) hG hF hε'
  refine ⟨?_, ?_, ?_⟩
  · refine ht.trans_eq ?_
    rw [hC, hD]
    congr 2
    field_simp
    ring
  · -- the union bound over the coordinates
    have hGc : Gᶜ = ⋃ i, (fun x : ∀ i, Ω i => x i) ⁻¹' {a | b < |X i a|} := by
      ext x
      simp [G, not_le]
    change P.real Gᶜ ≤ _
    rw [hGc]
    refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun i _ => le_of_eq ?_)
    exact (measurePreserving_eval μ i).measureReal_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet
  · -- the conditional law given `G` is the product of the conditional laws
    set B : ∀ i, Set (Ω i) := fun i => {a | |X i a| ≤ b} with hBdef
    have hB : ∀ i, MeasurableSet (B i) := fun i => (B i).to_countable.measurableSet
    have hGpi : G = Set.pi Set.univ B := by
      ext x
      simp [G, B]
    have hGm : MeasurableSet G := G.to_countable.measurableSet
    have hPG : P G = ∏ i, μ i (B i) := by rw [hGpi, Measure.pi_pi]
    have hB0 : ∀ i, μ i (B i) ≠ 0 := by
      intro i h
      have h0 : P G = 0 := by rw [hPG]; exact Finset.prod_eq_zero (mem_univ i) h
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hG
      exact lt_irrefl 0 hG
    have : ∀ i, IsProbabilityMeasure ((μ i)[|B i]) := fun i => cond_isProbabilityMeasure (hB0 i)
    have hcondpi : (Measure.pi fun i => (μ i)[|B i]) = P[|G] := by
      refine Measure.pi_eq fun s hs => ?_
      rw [cond_apply hGm, hGpi, ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi,
        ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (measure_ne_top _ _)),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [cond_apply (hB i)]
    -- each coordinate is bounded under its conditional law
    have hint : ∀ i, Integrable (X i) ((μ i)[|B i]) := fun i => by
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable b ?_
      rw [ae_iff]
      have e : {a | ¬‖X i a‖ ≤ b} = (B i)ᶜ := by
        ext a
        simp [B, Real.norm_eq_abs]
      rw [e, cond_apply (hB i), Set.inter_compl_self, measure_empty, mul_zero]
    have hcoord : ∀ i, ∫ x, X i (x i) ∂(Measure.pi fun j => (μ j)[|B j]) =
        ∫ a, X i a ∂(μ i)[|B i] := fun i =>
      integral_comp_eval (measurable_of_countable _).aestronglyMeasurable
    have hintc : ∀ i, Integrable (fun x : ∀ j, Ω j => X i (x i))
        (Measure.pi fun j => (μ j)[|B j]) := fun i => integrable_comp_eval (hint i)
    change ∫ x, F x ∂P[|G] = _
    rw [← hcondpi, hFdef, integral_div, integral_finsetSum _ fun i _ => hintc i]
    simp only [hcoord]
    rfl

end MathlibExt.Probability.Concentration.McDiarmidOnGoodSet
