/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.TimeBounded
public import CSLibExt.TheoryOfComputation.ProbabilisticTimeBoundedKolmogorovComplexity
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The hypothesis of polynomial-time symmetry of information

* `Cslib.Kolmogorov.PolynomialTimeSymmetryOfInformation`: the hypothesis for a time-bounded
  complexity measure $\mu^t$, given by its values $\mu^t(x)$ and $\mu^t(x \mid y)$.
* `Cslib.Kolmogorov.TimeBoundedKSymmetryOfInformation`: the hypothesis for the time-bounded
  Kolmogorov complexity $K^t$ relative to a multi-tape Turing machine.
* `Cslib.Kolmogorov.ProbabilisticTimeBoundedKSymmetryOfInformation`: the hypothesis for the
  probabilistic time-bounded Kolmogorov complexity $\mathrm{pK}^t$ relative to a timed execution
  interface.
* `Cslib.Kolmogorov.polynomialTimeSymmetryOfInformation_iff_real`: the same hypothesis with a real
  constant and the real logarithm.

The first three are definitions of hypotheses. Nothing in this module shows that one of them holds
or fails for a universal machine.

## Conventions

A time-bounded complexity measure is given by two functions: `plain t x` is $\mu^t(x)$ and
`cond t x y` is $\mu^t(x \mid y)$, with values in $\mathbb{N} \cup \{\infty\}$. The complexity of a
pair is the complexity of its pair description $\langle x, y \rangle = 1^{|x|} 0 x y$.
The error term is $c \lceil \log_2 t \rceil$, which is $0$ for $t \le 1$.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open Turing ProbabilisticTimeBoundedKolmogorovComplexityWanted

/-- **Polynomial-time symmetry of information.** Let $\mu$ be a time-bounded complexity measure:
for a natural number $t$ and binary strings $x$ and $y$ it has a value $\mu^t(x)$ and a conditional
value $\mu^t(x \mid y)$, both in $\mathbb{N} \cup \{\infty\}$. For binary strings $x$ and $y$ let
$\langle x, y \rangle = 1^{|x|} 0 x y$ be their pair description and write
$\mu^t(x, y) = \mu^t(\langle x, y \rangle)$. *Polynomial-time symmetry of information for $\mu$* is
the hypothesis that there are a polynomial $p$ with natural coefficients and a natural number $c$
such that all binary strings $x$ and $y$ and all natural numbers $t \ge |x| + |y|$ satisfy
$$\mu^{p(t)}(x \mid y) + \mu^{p(t)}(y) \le \mu^t(x, y) + c \lceil \log_2 t \rceil .$$

The logarithm is read as $0$ at $t = 0$, so the error term is $0$ for $t \le 1$. The inequality
holds when $\mu^t(x, y) = \infty$; when $\mu^t(x, y)$ is finite it requires both terms on the left
to be finite. This is the definition of a hypothesis and does not assert that it holds for any
$\mu$. The repository page states it for $K^t$ and $\mathrm{pK}^t$, each relative to a fixed
universal machine; here $\mu$ is arbitrary, and no relation between $\mu^t(x)$ and
$\mu^t(x \mid y)$ is assumed. The page's comments on the reverse inequality and on the complexity
without a time bound are not part of this definition.

Source: as defined on the repository page *Polynomial-time symmetry of information hypothesis for
K^t and pK^t*, which credits L. Longpré and O. Watanabe, *On symmetry of information and polynomial
time invertibility*, Information and Computation 121(1), 1995 (not read; unverified), and
S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between One-Way Functions
and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035 (not read; unverified). -/
def PolynomialTimeSymmetryOfInformation (plain : ℕ → List Bool → ℕ∞)
    (cond : ℕ → List Bool → List Bool → ℕ∞) : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t : ℕ), x.length + y.length ≤ t →
    cond (p.eval t) x y + plain (p.eval t) y ≤
      plain t (pairDescribe x y) + ((c * Nat.clog 2 t : ℕ) : ℕ∞)

/-- **Polynomial-time symmetry of information for $K^t$.** Let $U$ be a multi-tape Turing machine
over the binary alphabet. For a natural number $t$ and binary strings $x$ and $y$, let $K^t(x)$ be
the least length of a binary string on which $U$ halts within $t$ steps with output $x$, and let
$K^t(x \mid y)$ be the least length of a binary string $q$ such that $U$ halts on the input
$1^{|y|} 0 y q$ within $t$ steps with output $x$; either is $\infty$ when there is no such string.
Write $K^t(x, y) = K^t(1^{|x|} 0 x y)$. The hypothesis is that there are a polynomial $p$ with
natural coefficients and a natural number $c$ such that all binary strings $x$ and $y$ and all
natural numbers $t \ge |x| + |y|$ satisfy
$$K^{p(t)}(x \mid y) + K^{p(t)}(y) \le K^t(x, y) + c \lceil \log_2 t \rceil ,$$
where the logarithm is read as $0$ at $t = 0$.

This is the definition of a hypothesis about $U$ and does not assert that it holds. The measure
$K^t$ is usually taken relative to a fixed universal machine; the definition does not require $U$ to
be universal.

Source: as defined on the repository page *Polynomial-time symmetry of information hypothesis for
K^t and pK^t*, for the measure $K^t$; the page credits L. Longpré and O. Watanabe, *On symmetry of
information and polynomial time invertibility*, Information and Computation 121(1), 1995 (not read;
unverified), and S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between
One-Way Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035 (not read;
unverified). -/
def TimeBoundedKSymmetryOfInformation {k : ℕ} {State : Type*} (U : MultiTapeTM k Bool State) :
    Prop :=
  PolynomialTimeSymmetryOfInformation (fun t ↦ timeBoundedK U fun _ ↦ t)
    fun t ↦ timeBoundedKGiven U fun _ ↦ t

/-- **Polynomial-time symmetry of information for $\mathrm{pK}^t$.** Let $U$ be a timed execution
interface: for binary strings $q$, $y$ and $w$ and a natural number $t$, the value $U(q, y, w, t)$
is either a binary string, read as the string that the program $q$ with auxiliary input $y$ and
public random string $w$ prints within $t$ steps, or undefined. For a natural number $t$ and binary
strings $x$ and $y$, let $\mathrm{pK}^t(x \mid y)$ be the least natural number $k$ such that, for at
least two thirds of the $2^t$ binary strings $w$ of length $t$, some program $q$ of length at most
$k$ has $U(q, y, w, t) = x$, and $\infty$ when there is no such $k$. Write
$\mathrm{pK}^t(x) = \mathrm{pK}^t(x \mid \varepsilon)$ for the empty string $\varepsilon$ and
$\mathrm{pK}^t(x, y) = \mathrm{pK}^t(1^{|x|} 0 x y)$. The hypothesis is that there are a polynomial
$p$ with natural coefficients and a natural number $c$ such that all binary strings $x$ and $y$ and
all natural numbers $t \ge |x| + |y|$ satisfy
$$\mathrm{pK}^{p(t)}(x \mid y) + \mathrm{pK}^{p(t)}(y) \le
  \mathrm{pK}^t(x, y) + c \lceil \log_2 t \rceil ,$$
where the logarithm is read as $0$ at $t = 0$.

This is the definition of a hypothesis about $U$ and does not assert that it holds. The measure
$\mathrm{pK}^t$ is usually taken relative to a fixed time-efficient universal machine; the
definition takes an arbitrary interface $U$ and requires neither universality nor efficiency.

Source: as defined on the repository page *Polynomial-time symmetry of information hypothesis for
K^t and pK^t*, for the measure $\mathrm{pK}^t$; the page credits L. Longpré and O. Watanabe, *On
symmetry of information and polynomial time invertibility*, Information and Computation 121(1), 1995
(not read; unverified), and S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A
Duality Between One-Way Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC
TR23-035 (not read; unverified). -/
def ProbabilisticTimeBoundedKSymmetryOfInformation
    (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)) : Prop :=
  PolynomialTimeSymmetryOfInformation (probabilisticTimeBoundedKolmogorovComplexity U).1.2.1
    (probabilisticTimeBoundedKolmogorovComplexity U).1.1

/-- **Symmetry of information with the real logarithm.** Let $\mu$ be a time-bounded complexity
measure, with values $\mu^t(x)$ and $\mu^t(x \mid y)$ in $\mathbb{N} \cup \{\infty\}$ for natural
numbers $t$ and binary strings $x$ and $y$, and write $\mu^t(x, y) = \mu^t(1^{|x|} 0 x y)$.
Polynomial-time symmetry of information holds for $\mu$ if and only if there are a polynomial $p$
with natural coefficients and a real number $c$ such that, for all binary strings $x$ and $y$ and
all natural numbers $t \ge |x| + |y|$ for which $\mu^t(x, y)$ is finite, the values
$\mu^{p(t)}(x \mid y)$ and $\mu^{p(t)}(y)$ are finite and
$$\mu^{p(t)}(x \mid y) + \mu^{p(t)}(y) \le \mu^t(x, y) + c \log_2 t ,$$
where $\log_2 0$ is read as $0$. So neither rounding the logarithm up nor taking the constant to be
a natural number changes the hypothesis.

Source: derived here. -/
theorem polynomialTimeSymmetryOfInformation_iff_real {plain : ℕ → List Bool → ℕ∞}
    {cond : ℕ → List Bool → List Bool → ℕ∞} :
    PolynomialTimeSymmetryOfInformation plain cond ↔
      ∃ (p : Polynomial ℕ) (c : ℝ), ∀ (x y : List Bool) (t n : ℕ), x.length + y.length ≤ t →
        plain t (pairDescribe x y) = n →
          ∃ a b : ℕ, cond (p.eval t) x y = a ∧ plain (p.eval t) y = b ∧
            (a + b : ℝ) ≤ n + c * Real.logb 2 t := by
  have hle (t : ℕ) : Real.logb 2 t ≤ Nat.clog 2 t := by
    have := Nat.le_ceil (Real.logb (2 : ℕ) t)
    rwa [Real.natCeil_logb_natCast] at this
  have hge (t : ℕ) : (Nat.clog 2 t : ℝ) ≤ 2 * Real.logb 2 t := by
    rcases le_or_gt t 1 with ht | ht
    · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
      all_goals simp
    · have h1 : (1 : ℝ) ≤ Real.logb 2 t := by
        rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
        exact_mod_cast ht
      have h2 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
      have h3 := Real.natCeil_logb_natCast 2 t
      push_cast at h3
      rw [h3] at h2
      linarith
  have hnonneg (t : ℕ) : 0 ≤ Real.logb 2 t := by linarith [hle t, hge t]
  constructor
  · rintro ⟨p, c, h⟩
    refine ⟨p, 2 * c, fun x y t n hxy hn ↦ ?_⟩
    have hsum := h x y t hxy
    rw [hn, ← Nat.cast_add] at hsum
    have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsum
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top hfin le_self_add)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top hfin le_add_self)
    refine ⟨a, b, ha.symm, hb.symm, ?_⟩
    rw [← ha, ← hb] at hsum
    have hnat : a + b ≤ n + c * Nat.clog 2 t := by exact_mod_cast hsum
    have hreal : (a + b : ℝ) ≤ n + c * Nat.clog 2 t := by exact_mod_cast hnat
    have := mul_le_mul_of_nonneg_left (hge t) (Nat.cast_nonneg (α := ℝ) c)
    linarith
  · rintro ⟨p, c, h⟩
    refine ⟨p, ⌈c⌉₊, fun x y t hxy ↦ ?_⟩
    rcases eq_or_ne (plain t (pairDescribe x y)) ⊤ with htop | hfin
    · rw [htop, top_add]
      exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
      obtain ⟨a, b, ha, hb, hab⟩ := h x y t n hxy hn.symm
      rw [ha, hb, ← hn]
      have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil c) (hnonneg t)
      have h2 := mul_le_mul_of_nonneg_left (hle t) (Nat.cast_nonneg (α := ℝ) ⌈c⌉₊)
      have hreal : (a + b : ℝ) ≤ n + ⌈c⌉₊ * Nat.clog 2 t := by linarith
      have hnat : a + b ≤ n + ⌈c⌉₊ * Nat.clog 2 t := by exact_mod_cast hreal
      exact_mod_cast hnat

end Cslib.Kolmogorov
