/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Star discrepancy

For points $x_1, \dots, x_n \in \mathbb{R}^d$, written `x 0, …, x (n - 1)`, and a corner
$a \in [0,1]^d$, the local discrepancy $\delta(a)$ is the fraction of the points in the anchored
box $[0, a) = \prod_j [0, a_j)$ minus the volume $\prod_j a_j$ of that box, and the star
discrepancy $D_n^*$ is the supremum of $|\delta(a)|$ over $a \in [0,1]^d$. The boxes are
half-open, the fraction is read as $0$ when $n = 0$, and for $d = 0$ the box is the whole
(one-point) space, of volume $1$.

## Main declarations

* `anchoredBox`, `localDiscrepancy`, `starDiscrepancy`: the definitions above.
* `abs_localDiscrepancy_le_one`, `starDiscrepancy_nonneg`, `starDiscrepancy_le_one`,
  `abs_localDiscrepancy_le_starDiscrepancy`: $|\delta(a)| \le D_n^* \le 1$ and $0 \le D_n^*$,
  for every $n$, $d$ and every choice of points.
* `starDiscrepancy_fin_zero`: with no points, $D_0^* = 1$.
* `IsUniformlyDistributed`, `IsLowDiscrepancy`: uniformly distributed sequences in $[0,1]^d$,
  and sequences with $D_n^* = O(n^{-1} (\log n)^d)$.

## References

* [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1, p. 14,
  Definition 2.1; §3.1, p. 32)][niederreiter1992random] (not read; unverified)
* [J. Kiefer, *On large deviations of the empiric d.f. of vector chance variables and a law of the
  iterated logarithm* (§1, Theorem 2, p. 650)][kiefer1961large]
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace MathlibExt.Analysis.QuasiMonteCarlo

variable {d n : ℕ}

/-- **Anchored box.** For $a = (a_1, \dots, a_d) \in \mathbb{R}^d$, the anchored box with opposite
corner $a$ is the half-open box
$$[0, a) = \prod_{j=1}^d [0, a_j) = \{y \in \mathbb{R}^d : 0 \le y_j < a_j \text{ for every } j\}.$$
For $d = 0$ there is no condition on the coordinates, so the box is the whole (one-point) space
$\mathbb{R}^0$.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1, p. 14,
Definition 2.1, the boxes of the star discrepancy)][niederreiter1992random] (not read; unverified).
Allowing every $a \in \mathbb{R}^d$ and $d = 0$ is this definition's convention. -/
def anchoredBox (a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j => Set.Ico 0 (a j)

open Classical in
/-- **Local discrepancy.** For points $x_1, \dots, x_n \in \mathbb{R}^d$ (written
`x 0, …, x (n - 1)`) and $a \in \mathbb{R}^d$, the local discrepancy is
$$\delta(a) = \delta(a; x_1, \dots, x_n)
  = \frac1n \#\{1 \le i \le n : x_i \in [0, a)\} - \prod_{j=1}^d a_j,$$
the fraction of the points in the anchored box $[0, a)$ minus the product $\prod_j a_j$, the
volume of $[0, a)$ when every $a_j \ge 0$ (Mathlib's `Real.volume_pi_Ico_toReal`). Points are
counted with multiplicity (the $x_i$ need not be distinct). When $n = 0$ the fraction is read as
$0$ ($0 / 0 = 0$), so $\delta(a) = -\prod_j a_j$. For $d = 0$ the product is empty and equals
$1$.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1, p. 14,
the counting function, the discrepancy (2.4) and Definition 2.1)][niederreiter1992random] (not read;
unverified). Allowing any points of $\mathbb{R}^d$, any $a \in \mathbb{R}^d$, $n = 0$ and $d = 0$ is
this definition's convention. -/
noncomputable def localDiscrepancy (x : Fin n → Fin d → ℝ) (a : Fin d → ℝ) : ℝ :=
  ((Finset.univ.filter fun i => x i ∈ anchoredBox a).card : ℝ) / n - ∏ j, a j

/-- **Star discrepancy.** For points $x_1, \dots, x_n \in \mathbb{R}^d$ (written
`x 0, …, x (n - 1)`), the star discrepancy is
$$D_n^* = D_n^*(x_1, \dots, x_n) = \sup_{a \in [0,1]^d} |\delta(a; x_1, \dots, x_n)|,$$
where
$$\delta(a; x_1, \dots, x_n) = \frac1n \#\{1 \le i \le n : x_i \in [0, a)\} - \prod_{j=1}^d a_j$$
is the local discrepancy: the fraction of the points in the half-open anchored box
$[0, a) = \prod_j [0, a_j)$ minus the volume $\prod_j a_j$ of that box
(Mathlib's `Real.volume_pi_Ico_toReal`). The supremum is the real supremum `⨆` over the
corners $a$ with $0 \le a_j \le 1$ for every $j$; points are counted with multiplicity. When
$n = 0$ the fraction is read as $0$, and for $d = 0$ the box is the whole space and the product
is $1$.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1, p. 14,
Definition 2.1)][niederreiter1992random] (not read; unverified); [J. Kiefer, *On large deviations of
the empiric d.f. of vector chance variables and a law of the iterated logarithm* (§1, p. 650,
Theorem 2, equation (1.6), the law of the iterated logarithm)][kiefer1961large]. Allowing any points
of $\mathbb{R}^d$, $n = 0$ and $d = 0$ is this definition's convention.

Source claims: For $d = 1$, $n \ge 1$ and samples in $[0,1]$, using $D_n^*$ as a test statistic
for uniformity gives the two-sided Kolmogorov test (Niederreiter, §7.2, pp. 166–167 (not read;
unverified)). For independent random points with a common continuous distribution function $F$ on
$\mathbb{R}^m$ with $m \ge 1$, Kiefer's Theorem 2, equation (1.6), p. 650, states that almost surely
$\limsup_{n\to\infty} n^{1/2} D_n / (2^{-1} \log\log n)^{1/2} = 1$, where $D_n$ is the
supremum over $x \in \mathbb{R}^m$ of the absolute difference between the fraction of the points
in the closed orthant $\{y : y_j \le x_j \text{ for every } j\}$ and its probability under $F$;
Kiefer, §1, p. 649, recalls that Chung's estimate gives this law for $m = 1$. Niederreiter,
§7.2, pp. 166–167, equations (7.1) and (7.4), gives this law of the iterated logarithm for
independent uniform points in $[0,1]^d$ with $d \ge 1$ and $D_n^*$ (not read; unverified). -/
noncomputable def starDiscrepancy (x : Fin n → Fin d → ℝ) : ℝ :=
  ⨆ a : Set.Icc (0 : Fin d → ℝ) 1, |localDiscrepancy x a|

/-- **Local discrepancy is at most one.** For every $n, d \ge 0$, all points
$x_1, \dots, x_n \in \mathbb{R}^d$ and every $a \in [0,1]^d$, the local discrepancy satisfies
$|\delta(a; x_1, \dots, x_n)| \le 1$: the fraction of the points in $[0, a)$ (read as $0$ when
$n = 0$) and the volume $\prod_j a_j$ both lie in $[0, 1]$.

Sources: derived here. -/
theorem abs_localDiscrepancy_le_one (x : Fin n → Fin d → ℝ) {a : Fin d → ℝ}
    (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1) : |localDiscrepancy x a| ≤ 1 := by
  classical
  set c : ℝ := ((Finset.univ.filter fun i => x i ∈ anchoredBox a).card : ℝ) / n with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc]
    · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hv0 : 0 ≤ ∏ j, a j := Finset.prod_nonneg fun j _ => ha.1 j
  have hv1 : ∏ j, a j ≤ 1 := Finset.prod_le_one₀ (fun j _ => ha.1 j) fun j _ => ha.2 j
  have : localDiscrepancy x a = c - ∏ j, a j := rfl
  rw [this, abs_le]
  constructor <;> linarith

/-- **Local discrepancy is at most the star discrepancy.** For all points
$x_1, \dots, x_n \in \mathbb{R}^d$ and every $a \in [0,1]^d$,
$|\delta(a; x_1, \dots, x_n)| \le D_n^*(x_1, \dots, x_n)$.

Sources: derived here from the bound $|\delta(a)| \le 1$ (`abs_localDiscrepancy_le_one`). -/
theorem abs_localDiscrepancy_le_starDiscrepancy (x : Fin n → Fin d → ℝ) {a : Fin d → ℝ}
    (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1) : |localDiscrepancy x a| ≤ starDiscrepancy x :=
  le_ciSup (f := fun b : Set.Icc (0 : Fin d → ℝ) 1 => |localDiscrepancy x b|)
    ⟨1, Set.forall_mem_range.2 fun b => abs_localDiscrepancy_le_one x b.2⟩ ⟨a, ha⟩

/-- **Star discrepancy is nonnegative.** For all $n, d \ge 0$ and all points
$x_1, \dots, x_n \in \mathbb{R}^d$, $0 \le D_n^*(x_1, \dots, x_n)$.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1, p. 14,
the range $[0,1]$ of the discrepancy)][niederreiter1992random] (not read; unverified); this form,
for every $n$, $d$ and all points, is derived here. -/
theorem starDiscrepancy_nonneg (x : Fin n → Fin d → ℝ) : 0 ≤ starDiscrepancy x :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- **Star discrepancy is at most one.** For all $n, d \ge 0$ and all points
$x_1, \dots, x_n \in \mathbb{R}^d$, $D_n^*(x_1, \dots, x_n) \le 1$.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1, p. 14,
the range $[0,1]$ of the discrepancy)][niederreiter1992random] (not read; unverified); this form,
for every $n$, $d$ and all points, is derived here. -/
theorem starDiscrepancy_le_one (x : Fin n → Fin d → ℝ) : starDiscrepancy x ≤ 1 :=
  Real.iSup_le (fun a => abs_localDiscrepancy_le_one x a.2) zero_le_one

/-- **Star discrepancy of no points.** For every $d \ge 0$, the star discrepancy of the empty
family of points of $\mathbb{R}^d$ is $D_0^* = 1$, the fraction of points in the local
discrepancy being read as $0$ when $n = 0$.

Sources: derived here. Reading the fraction as $0$ when $n = 0$ is the star discrepancy's
convention; the source's definition, [H. Niederreiter, *Random Number Generation and Quasi-Monte
Carlo Methods* (§2.1, p. 14, Definition 2.1)][niederreiter1992random] (not read; unverified), takes
$n \ge 1$. -/
theorem starDiscrepancy_fin_zero (x : Fin 0 → Fin d → ℝ) : starDiscrepancy x = 1 := by
  refine le_antisymm (starDiscrepancy_le_one x) ?_
  have h := abs_localDiscrepancy_le_starDiscrepancy x
    (a := 1) ⟨zero_le_one, le_rfl⟩
  simpa [localDiscrepancy] using h

open Classical in
/-- **Uniformly distributed sequence.** A sequence $x_1, x_2, \dots$ of points of
$\mathbb{R}^d$ (written `x 0, x 1, …`) is uniformly distributed in $[0,1]^d$ if, for every
subinterval $J = \prod_{j=1}^d J_j$ of $[0,1]^d$,
$$\lim_{n\to\infty} \frac1n \#\{1 \le i \le n : x_i \in J\} = \lambda_d(J),$$
where $\lambda_d$ is Lebesgue measure. Here a subinterval is a product of intervals
$J_j \subseteq [0,1]$ of any kind (open, closed or half-open at either end, a single point, or
empty), an interval being a set that contains every point between two of its points.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1, p. 14,
equation (2.3))][niederreiter1992random] (not read; unverified). Reading "subinterval" as a product
of intervals of any kind, and allowing points outside $[0,1]^d$, is this definition's convention. -/
def IsUniformlyDistributed (x : ℕ → Fin d → ℝ) : Prop :=
  ∀ J : Fin d → Set ℝ, (∀ j, (J j).OrdConnected ∧ J j ⊆ Set.Icc 0 1) →
    Tendsto (fun N : ℕ => ((Finset.range N).filter fun i => x i ∈ Set.pi Set.univ J).card / (N : ℝ))
      atTop (𝓝 (volume (Set.pi Set.univ J)).toReal)

/-- **Low-discrepancy sequence.** A sequence $x_1, x_2, \dots$ of points of $\mathbb{R}^d$
(written `x 0, x 1, …`) is a low-discrepancy sequence if the star discrepancy of its first $n$
points satisfies
$$D_n^*(x_1, \dots, x_n) = O\!\left(\frac{(\log n)^d}{n}\right) \quad (n \to \infty),$$
that is, $D_n^* \le C (\log n)^d / n$ for some constant $C$ and every large enough $n$; here
$\log$ is the natural logarithm and $D_n^*$ is the star discrepancy.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§3.1, p. 32,
the convention for low-discrepancy sequences)][niederreiter1992random] (not read; unverified).
Allowing points outside $[0,1]^d$ is this definition's convention. -/
def IsLowDiscrepancy (x : ℕ → Fin d → ℝ) : Prop :=
  (fun N : ℕ => starDiscrepancy fun i : Fin N => x i) =O[atTop]
    fun N : ℕ => Real.log N ^ d / N

end MathlibExt.Analysis.QuasiMonteCarlo
