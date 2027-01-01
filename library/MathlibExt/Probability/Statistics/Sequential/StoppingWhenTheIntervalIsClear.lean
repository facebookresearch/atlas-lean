/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HoeffdingBounded
public import MathlibExt.Probability.Statistics.Sequential.NormalMixtureBoundary

/-! # Stopping when the interval is clear

Two models answer independent questions drawn with the same law, one question after the other, and
the running difference of their scores is shown with its interval. May one stop as soon as the
interval leaves $0$? With a width $c/\sqrt n$, for any fixed $c$, the answer is no: for independent
variables with the same law and a finite positive variance the average differs from the mean by more
than $c/\sqrt n$ at some $n$ with probability $1$, so a test repeated at a fixed level rejects a
true hypothesis with probability $1$ (this follows from a theorem of the library, for every law with
a finite positive variance, after R. Durrett, *Probability: Theory and Examples*, 5th ed., Exercise
3.4.2(a), and H. Robbins 1952, Section 4, who states it for normal observations with mean $0$ and
variance $1$; see References). With widths that hold at every $n$ the rule decides.

For random variables $X_1, X_2, \dots$ let $m_n$ be the average of the first $n$, and for
$\delta > 0$ let $r_n = \sqrt{\log(2n(n+1)/\delta)/(2n)}$.

* `width`: the width $r_n$.
* `decides_of_forall_abs_sub_lt`: for real sequences with $|m_n - \mu| < r_n$ for every $n \ge 1$
  and a real $\nu$, at every $n \ge 1$ with $|m_n - \nu| \ge r_n$ the number $m_n$ lies on the side
  of $\nu$ where $\mu$ lies, and every $n \ge 1$ with $2 r_n \le |\mu - \nu|$ has
  $|m_n - \nu| \ge r_n$.
* `measureReal_exists_width_le_le`: for independent random variables with values in $[0, 1]$ and
  every $\delta > 0$, the probability that $|m_n - \mu_n| \ge r_n$ for some $n \ge 1$, where $\mu_n$
  is the average of the first $n$ means, is at most $\delta$.
* `two_mul_width_le`: for $g > 0$, $\delta > 0$ and every $n \ge 1$ with
  $n g^2 \ge 8 \log(16/(g^2\sqrt\delta))$, $2 r_n \le g$.
* `le_measureReal_stopping_rule`: for independent random variables with values in $[0, 1]$ and the
  same mean $\mu$, every $\delta > 0$ and every real $\nu$, with probability at least $1 - \delta$
  the rule that stops at the first $n \ge 1$ with $|m_n - \nu| \ge r_n$ and names the side of $\nu$
  on which $m_n$ lies names the side of $\mu$ wherever it may stop, stops when $\mu \ne \nu$, at the
  latest at the first $n \ge 1$ with $n g^2 \ge 8 \log(16/(g^2\sqrt\delta))$ for $g = |\mu - \nu|$,
  and never stops when $\mu = \nu$.
* `le_measureReal_stopping_rule_normalMixture`: for adapted random variables on a standard Borel
  probability space whose increments minus a common mean $\mu$ are conditionally $1$-sub-Gaussian,
  every $\rho > 0$, $\alpha > 0$ and every real $\nu$, with probability at least $1 - \alpha$ the
  same rule with the normal mixture intervals names the side of $\mu$ wherever it may stop, stops
  when $\mu \ne \nu$ and never stops when $\mu = \nu$.

**Reading.** For two models whose scores on a question lie in $[0, 1]$, the difference
$D_i \in [-1, 1]$ of the scores gives $X_i = (1 + D_i)/2 \in [0, 1]$, and the reference $\nu = 1/2$
compares the models: the mean of $X_i$ is above $1/2$ exactly when the first model has the larger
mean score. With the width $r_n$, looking at every step costs a factor of order $\log n$ in the
square of the width: for $\delta = 1/20$ the ratio of $r_n$ to the width
$\sqrt{\log(2/\delta)/(2n)}$ of a single look is $\approx 1.5$, $1.9$, $2.2$ and $2.4$ at $n = 10$,
$100$, $1000$ and $10000$, with $r_{100} \approx 0.254$ against $\approx 0.136$ (not formalized).
This is the price of the union bound, not the least price: normal mixture intervals applied to
$2X_i$ give for the mean of $X_i$ a half-width of about $0.164$ at $n = 100$ for $\delta = 1/20$ and
$\rho = 1$ (not formalized). For $\delta = 1/20$ the first $n$ with $2r_n < g$ is $861$, $4062$ and
$18689$ for $g = 0.2$, $0.1$ and $0.05$, about $34$ to $47$ divided by $g^2$; with those normal
mixture intervals it is $293$, $1319$ and $5869$; the explicit bound
$(8/g^2)\log(16/(g^2\sqrt\delta))$ gives $1498$, $7101$ and $32839$ (not formalized). The rule names
the wrong side with probability at most $\delta$. Nothing is claimed on the best width, on dependent
questions for the width $r_n$, or on more than two models.

## References

* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, Corollary 1.1
  (stated for `Zᵢ ∈ [0, 1]`) and the first bullet after it (the range `[a, b]`) (not read;
  unverified)
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Exercise 3.4.2(a) (not read; unverified)
* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic
  confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991
  (not read; unverified)
* H. Robbins, Some aspects of the sequential design of experiments, Bull. Amer. Math. Soc. 58(5)
  (1952), 527–535, Section 4, p. 534 (not read; unverified)
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Real

namespace MathlibExt.Probability.Statistics.Sequential.StoppingWhenTheIntervalIsClear

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Width of the interval at time $n$.** For real $\delta > 0$ and $n \ge 1$,
$$r_n(\delta) = \sqrt{\frac{\log(2n(n+1)/\delta)}{2n}},$$
where the square root of a negative number is read as $0$; for $n \ge 1$ the logarithm is negative
exactly when $2n(n + 1) < \delta$, which needs $\delta > 4$. At $n = 0$ the formula gives $0$.

Source: introduced here. -/
noncomputable def width (δ : ℝ) (n : ℕ) : ℝ :=
  √(log (2 * n * (n + 1) / δ) / (2 * n))

/-- **For real sequences $m_n$ and $r_n$ and real numbers $\mu$ and $\nu$ with $|m_n - \mu| < r_n$
for every $n \ge 1$, at every $n \ge 1$ with $|m_n - \nu| \ge r_n$ the number $m_n$ lies on the side
of $\nu$ where $\mu$ lies, and every $n \ge 1$ with $2 r_n \le |\mu - \nu|$ has
$|m_n - \nu| \ge r_n$.** Let $m_n$ and $r_n$ be real sequences and $\mu$, $\nu$ real numbers with
$|m_n - \mu| < r_n$ for every $n \ge 1$. Then for every $n \ge 1$:

1. if $|m_n - \nu| \ge r_n$, then $\nu < m_n$ exactly when $\nu < \mu$;
2. if $2 r_n \le |\mu - \nu|$, then $|m_n - \nu| \ge r_n$.

Source: derived here. -/
theorem decides_of_forall_abs_sub_lt {m r : ℕ → ℝ} {a ν : ℝ}
    (h : ∀ n, 1 ≤ n → |m n - a| < r n) (n : ℕ) (hn : 1 ≤ n) :
    (r n ≤ |m n - ν| → (ν < m n ↔ ν < a)) ∧ (2 * r n ≤ |a - ν| → r n ≤ |m n - ν|) := by
  have hr := h n hn
  have h1 := le_abs_self (m n - a)
  have h2 := neg_abs_le (m n - a)
  refine ⟨fun hle ↦ ⟨fun hν ↦ ?_, fun hνa ↦ ?_⟩, fun h2r ↦ ?_⟩
  · rw [abs_of_pos (by linarith)] at hle
    linarith
  · by_contra hm
    push Not at hm
    rw [abs_of_nonpos (by linarith)] at hle
    linarith
  · -- The distance to `ν` is at least the gap minus the error.
    have := abs_sub_abs_le_abs_sub (a - ν) (m n - ν)
    rw [show a - ν - (m n - ν) = -(m n - a) by ring, abs_neg] at this
    linarith

/-- **For independent random variables with values in $[0, 1]$ and every $\delta > 0$, the
probability that for some $n \ge 1$ the average of the first $n$ of them differs from the average of
their means by at least $r_n(\delta) = \sqrt{\log(2n(n+1)/\delta)/(2n)}$ is at most $\delta$.** Let
$X_0, X_1, \dots$ be independent real random variables on a probability space, almost everywhere
measurable, with values in $[0, 1]$ almost surely, and let $\delta > 0$. For $n \ge 1$ let
$m_n = (X_0 + \dots + X_{n-1})/n$, $\mu_n = (\mathbb E X_0 + \dots + \mathbb E X_{n-1})/n$ and
$r_n = \sqrt{\log(2n(n+1)/\delta)/(2n)}$, the square root of a negative number being $0$. Then
$$\Pr\bigl(|m_n - \mu_n| \ge r_n \text{ for some } n \ge 1\bigr) \le \delta.$$

Source: derived here, except that the bound at each fixed $n$ is the two-sided Hoeffding inequality:
F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, Corollary 1.1
(stated for `Zᵢ ∈ [0, 1]`) and the first bullet after it (the range `[a, b]`) (not read;
unverified). -/
theorem measureReal_exists_width_le_le {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1) {δ : ℝ}
    (hδ : 0 < δ) :
    μ.real {ω | ∃ n, 1 ≤ n ∧
      width δ n ≤ |(∑ i ∈ range n, X i ω) / n - (∑ i ∈ range n, μ[X i]) / n|} ≤ δ := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rcases le_or_gt 1 δ with h1 | h1
  · exact measureReal_le_one.trans h1
  -- The bad event at time `n`.
  set A : ℕ → Set Ω := fun n ↦ {ω |
    width δ n ≤ |(∑ i ∈ range n, X i ω) / n - (∑ i ∈ range n, μ[X i]) / n|} with hA
  have hset : {ω | ∃ n, 1 ≤ n ∧
      width δ n ≤ |(∑ i ∈ range n, X i ω) / n - (∑ i ∈ range n, μ[X i]) / n|} =
      ⋃ n : ℕ, A (n + 1) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hA]
    constructor
    · rintro ⟨n, hn, h⟩
      exact ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩
    · rintro ⟨n, h⟩
      exact ⟨n + 1, by omega, h⟩
  -- Hoeffding's inequality at each time.
  have hstep : ∀ n : ℕ, μ.real (A (n + 1)) ≤ δ / ((n + 1) * (n + 2)) := by
    intro n
    set N := n + 1 with hN
    have hN0 : (0 : ℝ) < N := by positivity
    have hZ : iIndepFun (fun i : Fin N ↦ X i) μ := hind.precomp Fin.val_injective
    have hh := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hZ
      (fun i ↦ hmeas i) (fun i ↦ h01 i) (t := width δ N) (Real.sqrt_nonneg _)
    have hlog : 0 ≤ log (2 * N * (N + 1) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]
      have : (1 : ℝ) ≤ N := by simp [hN]
      nlinarith
    have hsq : width δ N ^ 2 = log (2 * N * (N + 1) / δ) / (2 * N) :=
      Real.sq_sqrt (div_nonneg hlog (by positivity))
    have hexp : 2 * exp (-2 * (N : ℝ) * width δ N ^ 2 / (1 - 0) ^ 2) =
        δ / ((n + 1) * (n + 2)) := by
      rw [hsq, show -2 * (N : ℝ) * (log (2 * N * (N + 1) / δ) / (2 * N)) / (1 - 0) ^ 2 =
        -log (2 * N * (N + 1) / δ) by field_simp; ring, exp_neg,
        exp_log (by positivity)]
      simp only [hN]
      push_cast
      field_simp
      ring
    rw [hexp] at hh
    refine le_of_eq_of_le (congrArg μ.real (Set.ext fun ω ↦ ?_)) hh
    simp only [hA, Set.mem_ofPred_eq, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω),
      Fin.sum_univ_eq_sum_range (fun i ↦ μ[X i]), one_div_mul_eq_div]
  -- The union bound, with `∑ 1 / ((n + 1) (n + 2)) = 1`.
  have hpart : ∀ M : ℕ, ∑ n ∈ range M, δ / ((n + 1) * (n + 2)) = δ * (M / (M + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have hmeasure : μ (⋃ n : ℕ, A (n + 1)) ≤ ENNReal.ofReal δ := by
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_)
    calc ∑ n ∈ range M, μ (A (n + 1))
        ≤ ∑ n ∈ range M, ENNReal.ofReal (δ / ((n + 1) * (n + 2))) := by
          refine sum_le_sum fun n _ ↦ ?_
          rw [← ofReal_measureReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hstep n)
      _ = ENNReal.ofReal (∑ n ∈ range M, δ / ((n + 1) * (n + 2))) :=
          (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal δ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hpart]
          have : (M : ℝ) / (M + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
  rw [hset, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hmeasure

/-- **For real numbers $g > 0$ and $\delta > 0$ and every $n \ge 1$ with
$n g^2 \ge 8 \log(16/(g^2\sqrt\delta))$, twice the width
$r_n(\delta) = \sqrt{\log(2n(n+1)/\delta)/(2n)}$ is at most $g$.** Let $g > 0$ and $\delta > 0$ be
real numbers and $n \ge 1$ an integer with $$n g^2 \ge 8 \log \frac{16}{g^2 \sqrt\delta},$$ and let
$r_n = \sqrt{\log(2n(n+1)/\delta)/(2n)}$, the square root of a negative number being $0$. Then
$2 r_n \le g$.

Source: derived here. -/
theorem two_mul_width_le {δ g : ℝ} (hδ : 0 < δ) (hg : 0 < g) {n : ℕ} (hn : 1 ≤ n)
    (h : 8 * log (16 / (g ^ 2 * √δ)) ≤ n * g ^ 2) : 2 * width δ n ≤ g := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  set x := n * g ^ 2 / 8 with hx
  have hx0 : 0 < x := by positivity
  set L := log (16 / (g ^ 2 * √δ)) with hL
  have hLx : L ≤ x := by rw [hx]; linarith
  have hlogx : log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  -- The argument of the logarithm is at most the square of `2 n / √δ = x · 16 / (g² √δ)`.
  have hkey : log (2 * n * (n + 1) / δ) ≤ 2 * (L + log x) := by
    have h2 : x * (16 / (g ^ 2 * √δ)) = 2 * n / √δ := by rw [hx]; field_simp; ring
    have h1 : 2 * (n : ℝ) * (n + 1) / δ ≤ (x * (16 / (g ^ 2 * √δ))) ^ 2 := by
      rw [h2, div_pow, Real.sq_sqrt hδ.le, div_le_div_iff_of_pos_right hδ]
      nlinarith
    calc log (2 * n * (n + 1) / δ) ≤ log ((x * (16 / (g ^ 2 * √δ))) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * (L + log x) := by
          rw [Real.log_pow, Real.log_mul hx0.ne' (by positivity)]
          push_cast
          ring
  have hA : log (2 * n * (n + 1) / δ) / (2 * n) ≤ (g / 2) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc log (2 * n * (n + 1) / δ) ≤ 2 * (L + log x) := hkey
      _ ≤ 4 * x := by linarith
      _ = (g / 2) ^ 2 * (2 * n) := by rw [hx]; ring
  have := Real.sqrt_le_sqrt hA
  rw [Real.sqrt_sq (by positivity)] at this
  rw [width]
  linarith

/-- **For independent random variables with values in $[0, 1]$ and the same mean $\mu$, every
$\delta > 0$ and every real $\nu$, with probability at least $1 - \delta$ the rule that stops at the
first $n \ge 1$ with $|m_n - \nu| \ge r_n(\delta)$ and names the side of $\nu$ on which $m_n$ lies
names the side of $\mu$ wherever it may stop, may stop at every $n \ge 1$ with
$2 r_n(\delta) \le |\mu - \nu|$, stops when $\mu \ne \nu$, at the latest at the first $n \ge 1$ with
$n g^2 \ge 8 \log(16/(g^2\sqrt\delta))$ for $g = |\mu - \nu|$, and never stops when $\mu = \nu$.**
Let $X_0, X_1, \dots$ be independent real random variables on a probability space, almost everywhere
measurable, with values in $[0, 1]$ almost surely and $\mathbb E X_i = \mu$ for every $i$, and let
$\delta > 0$ and $\nu$ be real numbers. For $n \ge 1$ let $m_n = (X_0 + \dots + X_{n-1})/n$ and
$r_n = \sqrt{\log(2n(n+1)/\delta)/(2n)}$, the square root of a negative number being $0$. Then with
probability at least $1 - \delta$, simultaneously:

1. for every $n \ge 1$ with $|m_n - \nu| \ge r_n$: $\nu < m_n$ exactly when $\nu < \mu$;
2. for every $n \ge 1$ with $2 r_n \le |\mu - \nu|$: $|m_n - \nu| \ge r_n$;
3. if $\mu \ne \nu$, then some $n \ge 1$ has $|m_n - \nu| \ge r_n$, and every $n \ge 1$ with
   $n g^2 \ge 8 \log(16/(g^2\sqrt\delta))$, where $g = |\mu - \nu|$, has $|m_n - \nu| \ge r_n$;
4. if $\mu = \nu$, every $n \ge 1$ has $|m_n - \nu| < r_n$.

Source: derived here. -/
theorem le_measureReal_stopping_rule {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1) {a : ℝ}
    (hmean : ∀ i, μ[X i] = a) {δ : ℝ} (hδ : 0 < δ) (ν : ℝ) :
    1 - δ ≤ μ.real {ω | (∀ n, 1 ≤ n →
      (width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν| →
        (ν < (∑ i ∈ range n, X i ω) / n ↔ ν < a)) ∧
      (2 * width δ n ≤ |a - ν| → width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν|)) ∧
      (a ≠ ν → (∃ n, 1 ≤ n ∧ width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν|) ∧
        ∀ n : ℕ, 1 ≤ n → 8 * log (16 / (|a - ν| ^ 2 * √δ)) ≤ n * |a - ν| ^ 2 →
          width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν|) ∧
      (a = ν → ∀ n, 1 ≤ n → |(∑ i ∈ range n, X i ω) / n - ν| < width δ n)} := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  set B := {ω | ∃ n, 1 ≤ n ∧
    width δ n ≤ |(∑ i ∈ range n, X i ω) / n - (∑ i ∈ range n, μ[X i]) / n|} with hB
  have hBle : μ.real B ≤ δ := measureReal_exists_width_le_le hind hmeas h01 hδ
  -- Outside the bad event every average is within the width of `a`.
  have hsub : Bᶜ ⊆ {ω | (∀ n, 1 ≤ n →
      (width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν| →
        (ν < (∑ i ∈ range n, X i ω) / n ↔ ν < a)) ∧
      (2 * width δ n ≤ |a - ν| → width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν|)) ∧
      (a ≠ ν → (∃ n, 1 ≤ n ∧ width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν|) ∧
        ∀ n : ℕ, 1 ≤ n → 8 * log (16 / (|a - ν| ^ 2 * √δ)) ≤ n * |a - ν| ^ 2 →
          width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν|) ∧
      (a = ν → ∀ n, 1 ≤ n → |(∑ i ∈ range n, X i ω) / n - ν| < width δ n)} := by
    intro ω hω
    simp only [hB, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
    have hgood : ∀ n, 1 ≤ n → |(∑ i ∈ range n, X i ω) / n - a| < width δ n := by
      intro n hn
      have h := hω n hn
      have hmean' : (∑ i ∈ range n, μ[X i]) / n = a := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simp only [hmean, sum_const, card_range, nsmul_eq_mul]
        field_simp
      rwa [hmean'] at h
    have hdec := fun n hn ↦ decides_of_forall_abs_sub_lt (ν := ν) hgood n hn
    refine ⟨hdec, fun hne ↦ ?_, fun heq n hn ↦ heq ▸ hgood n hn⟩
    have hg : 0 < |a - ν| := abs_pos.2 (sub_ne_zero.2 hne)
    have hexpl : ∀ n : ℕ, 1 ≤ n → 8 * log (16 / (|a - ν| ^ 2 * √δ)) ≤ n * |a - ν| ^ 2 →
        width δ n ≤ |(∑ i ∈ range n, X i ω) / n - ν| := fun n hn h ↦
      (hdec n hn).2 (two_mul_width_le hδ hg hn h)
    refine ⟨?_, hexpl⟩
    -- A time beyond the explicit bound.
    obtain ⟨N, hN⟩ := exists_nat_ge (8 * log (16 / (|a - ν| ^ 2 * √δ)) / |a - ν| ^ 2)
    refine ⟨N + 1, by omega, hexpl (N + 1) (by omega) ?_⟩
    rw [div_le_iff₀ (by positivity)] at hN
    push_cast
    nlinarith [sq_nonneg (a - ν), sq_abs (a - ν)]
  have hU := measureReal_union_le (μ := μ) B Bᶜ
  rw [Set.union_compl_self, probReal_univ] at hU
  linarith [measureReal_mono (μ := μ) hsub]

-- Membership in a normal mixture interval: the distance to the centre is below the half-width.
private theorem mem_normalMixtureInterval_iff {ρ : NNReal} {α : ℝ} {x : ℕ → ℝ} {n : ℕ} {y : ℝ} :
    y ∈ normalMixtureInterval ρ α x n ↔
      |(∑ i ∈ range n, x (i + 1)) / n - y| < normalMixtureBoundary ρ α n / n := by
  rw [normalMixtureInterval, Set.mem_Ioo, abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **For adapted random variables on a standard Borel probability space whose increments minus a
common mean $\mu$ are conditionally $1$-sub-Gaussian, every $\rho > 0$, $\alpha > 0$ and every real
$\nu$, with probability at least $1 - \alpha$ the rule that stops at the first $n \ge 1$ at which
the normal mixture interval $I_n$ does not contain $\nu$, and names the side of $\nu$ on which the
average lies, names the side of $\mu$ wherever it may stop, stops when $\mu \ne \nu$ and never stops
when $\mu = \nu$.** Let $(\mathcal F_i)_{i \ge 0}$ be a filtration on a standard Borel probability
space, $(X_i)_{i \ge 0}$ real random variables with each $X_i$ measurable with respect to
$\mathcal F_i$, and $\mu$ a real number. Assume each $X_{i+1} - \mu$ is conditionally
$1$-sub-Gaussian given $\mathcal F_i$: $\exp(t(X_{i+1} - \mu))$ is integrable for every real $t$,
and almost surely the regular conditional distribution of $X_{i+1} - \mu$ given $\mathcal F_i$ has
moment generating function at most $\exp(t^2/2)$ at every real $t$. For real numbers $\rho > 0$,
$\alpha > 0$ and $\nu$, let $u(v) = \sqrt{(v + \rho)\log((v + \rho)/(\rho\alpha^2))}$,
$\bar X_n = (X_1 + \dots + X_n)/n$ and $I_n = (\bar X_n - u(n)/n, \bar X_n + u(n)/n)$. Then with
probability at least $1 - \alpha$, simultaneously:

1. for every $n \ge 1$ with $\nu \notin I_n$: $\nu < \bar X_n$ exactly when $\nu < \mu$;
2. if $\mu \ne \nu$, some $n \ge 1$ has $\nu \notin I_n$;
3. if $\mu = \nu$, every $n \ge 1$ has $\nu \in I_n$.

Source: derived here, except that item 3 is the simultaneous coverage of the normal mixture
intervals for the mean $\mu = \nu$: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon,
*Time-uniform, nonparametric, nonasymptotic confidence sequences*, The Annals of Statistics 49(2)
(2021), 1055–1080, DOI 10.1214/20-AOS1991: Eq. (2.1), p. 1058, and the text after it, p. 1059 (state
that a uniform boundary $u_\alpha$ gives
$\mathbb{P}(\forall t \ge 1 : \bar{X}_t - t^{-1} u_\alpha(V_t) \le \mu_t) \ge 1 - \alpha$, and
two-sided sequences from bounds on both tails), and §3.2, Lemma 2 and Eq. (3.6), pp. 1064–1065, and
Eq. (3.7), p. 1065 (state that the mixture boundary has crossing probability $\alpha$, for
$\alpha \in (0, 1)$, and the closed form (3.7) of the two-sided normal mixture boundary) (not read;
unverified); the library proves this coverage for conditionally $1$-sub-Gaussian increments, with
$V_n = n$, $l_0 = 1$, every $\alpha > 0$ and the open interval. Items 1 and 2 are derived here from
that coverage. -/
theorem le_measureReal_stopping_rule_normalMixture {Ω' : Type*} {m0 : MeasurableSpace Ω'}
    [StandardBorelSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {Y : ℕ → Ω' → ℝ} (a : ℝ) (hY : StronglyAdapted ℱ Y)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω ↦ Y (i + 1) ω - a) 1 P)
    {ρ : NNReal} (hρ : 0 < ρ) {α : ℝ} (hα : 0 < α) (ν : ℝ) :
    1 - α ≤ P.real {ω | (∀ n, 1 ≤ n → ν ∉ normalMixtureInterval ρ α (fun i ↦ Y i ω) n →
        (ν < (∑ i ∈ range n, Y (i + 1) ω) / n ↔ ν < a)) ∧
      (a ≠ ν → ∃ n, 1 ≤ n ∧ ν ∉ normalMixtureInterval ρ α (fun i ↦ Y i ω) n) ∧
      (a = ν → ∀ n, 1 ≤ n → ν ∈ normalMixtureInterval ρ α (fun i ↦ Y i ω) n)} := by
  refine (le_measureReal_forall_mem_normalMixtureInterval a hY hSG hρ hα).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  -- On the coverage event every average is within the half-width of `a`.
  have hgood : ∀ n, 1 ≤ n → |(∑ i ∈ range n, Y (i + 1) ω) / n - a| <
      normalMixtureBoundary ρ α n / n := fun n hn ↦ mem_normalMixtureInterval_iff.1 (hω n hn)
  have hdec := fun n hn ↦ decides_of_forall_abs_sub_lt (ν := ν) hgood n hn
  refine ⟨fun n hn hν ↦ (hdec n hn).1 (not_lt.1 fun h ↦ hν
    (mem_normalMixtureInterval_iff.2 h)), fun hne ↦ ?_, fun heq n hn ↦ heq ▸ hω n hn⟩
  -- The intervals shrink, so one of them leaves out `ν`.
  have hg : 0 < |a - ν| := abs_pos.2 (sub_ne_zero.2 hne)
  have hev := (tendsto_two_mul_normalMixtureBoundary_div hρ hα).eventually (gt_mem_nhds hg)
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop 1).and hev).exists
  refine ⟨n, hn, fun hmem ↦ ?_⟩
  have h2 := (hdec n hn).2 (by rw [mul_div_assoc] at hlt; linarith)
  exact absurd (mem_normalMixtureInterval_iff.1 hmem) (not_lt.2 h2)

end MathlibExt.Probability.Statistics.Sequential.StoppingWhenTheIntervalIsClear
