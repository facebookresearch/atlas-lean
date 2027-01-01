/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Basic.Real.Sign
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sums and averages with a finite moment of order between 1 and 2

Some rewards are huge and rare, so that their variance may be infinite while their moment of
order $p$ is finite for some $p \in [1, 2]$. How fast does the average of $n$ such rewards
approach its mean, and can another estimate of the mean do better?

* `abs_add_rpow_le`: for $1 \le p \le 2$ and real $x, y$,
  $|x + y|^p \le |x|^p + p \operatorname{sign}(x) |x|^{p-1} y + 2^{2-p} |y|^p$.
* `moment_sum_le`: for $1 \le p \le 2$, a finite measure, a filtration and real functions
  $D_0, \dots, D_n$ with finite moments of order $p$, each $D_k$ measurable for the $k$-th
  $\sigma$-algebra and, for $k \ge 1$, with conditional mean $0$ given the $(k-1)$-th one,
  $\mathbb E|D_0 + \dots + D_n|^p \le \mathbb E|D_0|^p + 2^{2-p} \sum_{k=1}^n \mathbb E|D_k|^p$.
* `moment_mean_le`: for $1 \le p \le 2$, a finite measure, a filtration and $n \ge 1$ rewards
  $X_0, \dots, X_{n-1}$ with finite moments of order $p$, each $X_k$ measurable for the $k$-th
  $\sigma$-algebra and, for $k \ge 1$, with conditional mean $a$ given the $(k-1)$-th one, and
  with $\mathbb E|X_k - a|^p \le M$, the average $\bar X$ satisfies
  $\mathbb E|\bar X - a|^p \le 2^{2-p} M n^{1-p}$, and the measure of $\{|\bar X - a| \ge t\}$ is
  at most $2^{2-p} M / (n^{p-1} t^p)$ for every $t > 0$.
* `rareValueLaw`: the law on $\mathbb R$ with mass $1 - 1/n$ at $0$ and mass $1/n$ at
  $n^{1/p}$.
* `isProbabilityMeasure_rareValueLaw`: this law is a probability measure.
* `rareValueLaw_moments`: for $n \ge 1$ and $p > 0$ this law has $\mathbb E|X|^p = 1$, mean
  $h = n^{1/p}/n = n^{-(p-1)/p}$ and central moment
  $\mathbb E|X - h|^p = (1 - 1/n)^p + (1 - 1/n) n^{1-p}$, at most $2$ for $p \ge 1$.
* `two_laws_lower_bound`: for $n \ge 2$ draws and every real $p$, every deterministic estimate of
  the mean, that is every function of the draws, misses it by at least $h/2$ with probability $1$
  under the point mass at $0$ or with probability at least $(1 - 1/n)^n \ge 1/4$ under this law.

**Reading.** For $1 \le p \le 2$ and $n \ge 1$ rewards with $\mathbb E|X_k - a|^p \le M$, each but
the first with conditional mean $a$ given the past, the bound is
$(\mathbb E|\bar X - a|^p)^{1/p} \le (2^{2-p} M)^{1/p} n^{-(p-1)/p}$: for fixed $p$ and $M$, $100$
times more rewards divide it by $100^{(p-1)/p}$, about $4.6$ for $p = 3/2$, $10$ for $p = 2$ and $1$
for $p = 1$. For $n \ge 2$ and $p \ge 1$, the point mass at $0$ and the law with mass $1 - 1/n$ at
$0$ and $1/n$ at $n^{1/p}$ both have $\mathbb E|X|^p \le 1$ and central moments of order $p$ at most
$2$, their means differ by $h = n^{-(p-1)/p}$, and every deterministic estimate computed from $n$
independent draws misses the mean by at least $h/2$ with probability at least $1/4$ under one of
them: at the fixed probability $1/4$, no deterministic estimate has an error of smaller order in $n$
over all laws with $\mathbb E|X - \mathbb E X|^p \le 2$. For $p = 1$ and $n \ge 2$ the two means
differ by $h = 1$.

**Not claimed:** the best constant (the constant $2^{2-p}$ is $1$ for $p = 2$ and $2$ for $p = 1$),
exponential tails, randomized estimates, an unknown $p$, or medians of means.

## References

* B. von Bahr and C.-G. Esseen, *Inequalities for the rth absolute moment of a sum of random
  variables, 1 ≤ r ≤ 2*, Annals of Mathematical Statistics 36 (1965) (not read; unverified).
* Y. Polyanskiy and Y. Wu, Information Theory: From Coding to Learning (Cambridge University Press,
  2025), Theorem 7.7(a), eq. (7.19) (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter

namespace MathlibExt.Probability.Moments.SumsWithFiniteLowMoment

-- The signed power `sign t * |t| ^ q` grows by at most `2 ^ (1 - q) * (a - b) ^ q` from `b` to
-- `a ≥ b`, for `0 ≤ q ≤ 1`.
private lemma sign_rpow_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b : ℝ} (hab : b ≤ a) :
    Real.sign a * |a| ^ q - Real.sign b * |b| ^ q ≤ 2 ^ (1 - q) * (a - b) ^ q := by
  have h2 : (1 : ℝ) ≤ 2 ^ (1 - q) := Real.one_le_rpow (by norm_num) (by linarith)
  have hpos : ∀ a b : ℝ, 0 < b → b ≤ a →
      Real.sign a * |a| ^ q - Real.sign b * |b| ^ q ≤ 2 ^ (1 - q) * (a - b) ^ q := by
    intro a b hb hab
    have ha : 0 < a := hb.trans_le hab
    have hab' : 0 ≤ a - b := by linarith
    have hpow : 0 ≤ (a - b) ^ q := Real.rpow_nonneg hab' q
    rw [Real.sign_of_pos ha, Real.sign_of_pos hb, one_mul, one_mul, abs_of_pos ha,
      abs_of_pos hb]
    have h := Real.rpow_add_le_add_rpow hab' hb.le hq0 hq1
    rw [sub_add_cancel] at h
    nlinarith
  have hle : ∀ t : ℝ, Real.sign t * |t| ^ q ≤ |t| ^ q := fun t => by
    have := Real.rpow_nonneg (abs_nonneg t) q
    rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> linarith
  have hge : ∀ t : ℝ, -|t| ^ q ≤ Real.sign t * |t| ^ q := fun t => by
    have := Real.rpow_nonneg (abs_nonneg t) q
    rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> linarith
  rcases lt_or_ge 0 b with hb | hb
  · exact hpos a b hb hab
  rcases lt_or_ge a 0 with ha | ha
  · have h := hpos (-b) (-a) (by linarith) (by linarith)
    rw [Real.sign_neg, Real.sign_neg, abs_neg, abs_neg, show -b - -a = a - b by ring] at h
    linarith
  · -- `b ≤ 0 ≤ a`: concavity of `t ↦ t ^ q` at `a` and `-b`
    have hc := (Real.concaveOn_rpow hq0 hq1).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (neg_nonneg.2 hb))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have e1 : 1 / 2 * a + 1 / 2 * -b = (a - b) / 2 := by ring
    rw [e1, Real.div_rpow (by linarith) (by norm_num)] at hc
    have e2 : (2 : ℝ) ^ (1 - q) = 2 / 2 ^ q := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    have h2q : 0 < (2 : ℝ) ^ q := by positivity
    rw [e2]
    have hA := hle a
    have hB := hge b
    rw [abs_of_nonneg ha] at hA ⊢
    rw [abs_of_nonpos hb] at hB ⊢
    rw [div_mul_eq_mul_div, le_div_iff₀ h2q]
    rw [le_div_iff₀ h2q] at hc
    have hsum : Real.sign a * a ^ q - Real.sign b * (-b) ^ q ≤ a ^ q + (-b) ^ q := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hsum h2q.le]

-- The signed power, used in the derivative of `|u| ^ p` for `p > 1`:
-- `|u| ^ (p - 2) * u = sign u * |u| ^ (p - 1)`.
private lemma abs_rpow_sub_two_mul (p u : ℝ) :
    |u| ^ (p - 2) * u = Real.sign u * |u| ^ (p - 1) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have ha : |u| ≠ 0 := abs_ne_zero.2 hu.ne
    rw [Real.sign_of_neg hu, show u = -|u| by rw [abs_of_neg hu]; ring, abs_neg, abs_abs,
      mul_neg, neg_one_mul, ← Real.rpow_add_one ha]
    ring_nf
  · simp [Real.sign_zero]
  · have ha : |u| ≠ 0 := abs_ne_zero.2 hu.ne'
    rw [Real.sign_of_pos hu, show u = |u| by rw [abs_of_pos hu], abs_abs, one_mul,
      ← Real.rpow_add_one ha]
    ring_nf

-- The one-sided Hölder bound for the signed power along the direction `y`.
private lemma sign_rpow_mul_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x y : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    (Real.sign (x + s * y) * |x + s * y| ^ (p - 1) - Real.sign x * |x| ^ (p - 1)) * y ≤
      2 ^ (2 - p) * (s ^ (p - 1) * |y| ^ p) := by
  have hq0 : 0 ≤ p - 1 := by linarith
  have hq1 : p - 1 ≤ 1 := by linarith
  have e : (1 : ℝ) - (p - 1) = 2 - p := by ring
  have hc : 0 ≤ (2 : ℝ) ^ (2 - p) := by positivity
  rcases le_total 0 y with hy | hy
  · have h := sign_rpow_sub_le hq0 hq1 (a := x + s * y) (b := x) (by nlinarith)
    rw [e, show x + s * y - x = s * y by ring, Real.mul_rpow hs hy] at h
    have hyp : y ^ (p - 1) * y = |y| ^ p := by
      rw [abs_of_nonneg hy, ← Real.rpow_add_one' hy (by linarith)]
      ring_nf
    calc _ ≤ 2 ^ (2 - p) * (s ^ (p - 1) * y ^ (p - 1)) * y := mul_le_mul_of_nonneg_right h hy
      _ = _ := by rw [← hyp]; ring
  · have h := sign_rpow_sub_le hq0 hq1 (a := x) (b := x + s * y) (by nlinarith)
    rw [e, show x - (x + s * y) = s * -y by ring, Real.mul_rpow hs (by linarith)] at h
    have hyp : (-y) ^ (p - 1) * -y = |y| ^ p := by
      rw [abs_of_nonpos hy, ← Real.rpow_add_one' (by linarith) (by linarith)]
      ring_nf
    calc _ = (Real.sign x * |x| ^ (p - 1) -
          Real.sign (x + s * y) * |x + s * y| ^ (p - 1)) * -y := by ring
      _ ≤ 2 ^ (2 - p) * (s ^ (p - 1) * (-y) ^ (p - 1)) * -y :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = _ := by rw [← hyp]; ring

/-- **For $1 \le p \le 2$ and all real $x$ and $y$,
$|x + y|^p \le |x|^p + p \operatorname{sign}(x) |x|^{p-1} y + 2^{2-p} |y|^p$.** Here
$\operatorname{sign}(x)$ is $1$, $0$ or $-1$ according as $x$ is positive, zero or negative, so
that the middle term is $0$ for $x = 0$, and $|0|^0 = 1$. For $p = 2$ the inequality is the
identity $(x + y)^2 = x^2 + 2xy + y^2$; for $p = 1$ it reads
$|x + y| \le |x| + \operatorname{sign}(x) y + 2|y|$.

Source: derived here. Background: B. von Bahr and C.-G. Esseen, *Inequalities for the rth absolute
moment of a sum of random variables, 1 ≤ r ≤ 2*, Annals of Mathematical Statistics 36 (1965) (not
read; unverified). -/
theorem abs_add_rpow_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x y : ℝ) :
    |x + y| ^ p ≤ |x| ^ p + p * (Real.sign x * |x| ^ (p - 1)) * y + 2 ^ (2 - p) * |y| ^ p := by
  rcases hp1.eq_or_lt with rfl | hp1'
  · have hs : -|y| ≤ Real.sign x * y := by
      rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;>
        linarith [neg_abs_le y, le_abs_self y, abs_nonneg y]
    norm_num
    linarith [abs_add_le x y, abs_nonneg y]
  · set c : ℝ := 2 ^ (2 - p)
    let φ : ℝ → ℝ := fun s =>
      |x + s * y| ^ p - |x| ^ p - s * (p * (Real.sign x * |x| ^ (p - 1)) * y) -
        c * (s ^ p * |y| ^ p)
    have hanti : AntitoneOn φ (Set.Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (f' := fun s => p * |x + s * y| ^ (p - 2) * (x + s * y) * y -
          p * (Real.sign x * |x| ^ (p - 1)) * y - c * (p * s ^ (p - 1) * |y| ^ p)) ?_ ?_ ?_
      · refine Continuous.continuousOn ?_
        have h0 : (0 : ℝ) ≤ p := by linarith
        fun_prop (disch := exact fun _ => Or.inr h0)
      · intro s hs
        rw [interior_Icc] at hs
        have hlin : HasDerivAt (fun s : ℝ => x + s * y) y s := by
          simpa using ((hasDerivAt_id s).mul_const y).const_add x
        have h1 := (hasDerivAt_abs_rpow (x + s * y) hp1').comp s hlin
        have h2 := Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.1.ne')
        have h3 := ((h1.sub_const (|x| ^ p)).sub
          ((hasDerivAt_id s).mul_const (p * (Real.sign x * |x| ^ (p - 1)) * y))).sub
          ((h2.mul_const (|y| ^ p)).const_mul c)
        refine ((h3.congr_deriv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_)).hasDerivWithinAt
        · ring
        · simp only [φ, id, Pi.sub_apply, Function.comp_def]
      · intro s hs
        rw [interior_Icc] at hs
        have h := sign_rpow_mul_le hp1 hp2 x y hs.1.le
        rw [mul_assoc p, abs_rpow_sub_two_mul]
        have hp0 : 0 ≤ p := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h hp0]
    have h := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      zero_le_one
    have hp0 : p ≠ 0 := by linarith
    simp only [φ, zero_mul, add_zero, Real.zero_rpow hp0, mul_zero, sub_self,
      one_mul, Real.one_rpow] at h
    linarith

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

-- The sign function is measurable.
private lemma measurable_sign : Measurable Real.sign := by
  rw [← funext Real.div_abs_eq_sign]
  exact measurable_id.div continuous_abs.measurable

-- A bound of Young type: `|sign s * |s| ^ (p - 1) * d| ≤ |s| ^ p + |d| ^ p` for `p ≥ 1`.
private lemma abs_sign_rpow_mul_le {p : ℝ} (hp1 : 1 ≤ p) (s d : ℝ) :
    |Real.sign s * |s| ^ (p - 1) * d| ≤ |s| ^ p + |d| ^ p := by
  have hsg : |Real.sign s| ≤ 1 := by
    rcases Real.sign_apply_eq s with h | h | h <;> simp [h]
  have hq := Real.rpow_nonneg (abs_nonneg s) (p - 1)
  have h1 : |Real.sign s * |s| ^ (p - 1) * d| ≤ |s| ^ (p - 1) * |d| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq]
    nlinarith [abs_nonneg d, abs_nonneg (Real.sign s), mul_nonneg hq (abs_nonneg d)]
  refine h1.trans ?_
  have hs0 := Real.rpow_nonneg (abs_nonneg s) p
  have hd0 := Real.rpow_nonneg (abs_nonneg d) p
  rcases le_total |d| |s| with h | h
  · have e : |s| ^ (p - 1) * |s| = |s| ^ p := by
      rw [← Real.rpow_add_one' (abs_nonneg s) (by linarith)]; ring_nf
    nlinarith [mul_le_mul_of_nonneg_left h hq]
  · have hle : |s| ^ (p - 1) ≤ |d| ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg s) h (by linarith)
    have e : |d| ^ (p - 1) * |d| = |d| ^ p := by
      rw [← Real.rpow_add_one' (abs_nonneg d) (by linarith)]; ring_nf
    nlinarith [mul_le_mul_of_nonneg_right hle (abs_nonneg d)]

-- A variable with conditional mean `0` given `m` is orthogonal to every `m`-measurable factor
-- whose product with it is integrable.
private lemma integral_mul_eq_zero_of_condExp_eq_zero [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (f * g) μ) (hg : Integrable g μ) (h0 : μ[g | m] =ᵐ[μ] 0) :
    ∫ ω, f ω * g ω ∂μ = 0 := by
  have h := condExp_mul_of_stronglyMeasurable_left hf hfg hg
  calc ∫ ω, f ω * g ω ∂μ = ∫ ω, (μ[f * g | m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, (0 : Ω → ℝ) ω ∂μ :=
        integral_congr_ae (h.trans (h0.mono fun ω hω => by simp [Pi.mul_apply, hω]))
    _ = 0 := by simp

/-- **For $1 \le p \le 2$, a finite measure, a filtration
$\mathcal F_0 \subseteq \mathcal F_1 \subseteq \cdots$ and real functions $D_0, \dots, D_n$ with
finite moments of order $p$ such that each $D_k$ is $\mathcal F_k$-measurable and, for
$1 \le k \le n$, has conditional mean $0$ given $\mathcal F_{k-1}$,
$\mathbb E|D_0 + \dots + D_n|^p \le \mathbb E|D_0|^p + 2^{2-p} \sum_{k=1}^n \mathbb E|D_k|^p$.**
Let $\mu$ be a finite measure on a set $\Omega$, with integrals written $\mathbb E$, let
$(\mathcal F_k)_{k \ge 0}$ be a filtration of $\sigma$-algebras on $\Omega$, let $n \ge 0$ and
$1 \le p \le 2$, and let $D_0, \dots, D_n$ be real functions on $\Omega$ with
$\mathbb E|D_k|^p < \infty$ such that $D_k$ is $\mathcal F_k$-measurable for $k \le n$ and
$\mathbb E[D_k \mid \mathcal F_{k-1}] = 0$ almost everywhere for $1 \le k \le n$. No condition is
put on the mean of $D_0$. Then $\mathbb E|D_0 + \dots + D_n|^p < \infty$ and
$$
\mathbb E\Big|\sum_{k=0}^{n} D_k\Big|^p
  \le \mathbb E|D_0|^p + 2^{2-p} \sum_{k=1}^{n} \mathbb E|D_k|^p.
$$
The constant $2^{2-p}$ is $1$ for $p = 2$ and $2$ for $p = 1$.

Source: derived here. Background: B. von Bahr and C.-G. Esseen, *Inequalities for the rth absolute
moment of a sum of random variables, 1 ≤ r ≤ 2*, Annals of Mathematical Statistics 36 (1965) (not
read; unverified). -/
theorem moment_sum_le [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {D : ℕ → Ω → ℝ} {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} (hD : ∀ k ≤ n, StronglyMeasurable[ℱ k] (D k))
    (hLp : ∀ k ≤ n, MemLp (D k) (ENNReal.ofReal p) μ)
    (hmean : ∀ k < n, μ[D (k + 1) | ℱ k] =ᵐ[μ] 0) :
    Integrable (fun ω => |∑ k ∈ range (n + 1), D k ω| ^ p) μ ∧
      ∫ ω, |∑ k ∈ range (n + 1), D k ω| ^ p ∂μ ≤
        ∫ ω, |D 0 ω| ^ p ∂μ + 2 ^ (2 - p) * ∑ k ∈ range n, ∫ ω, |D (k + 1) ω| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hint : ∀ f : Ω → ℝ, MemLp f (ENNReal.ofReal p) μ → Integrable (fun ω => |f ω| ^ p) μ := by
    intro f hf
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hf.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  set S : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ range (k + 1), D j ω with hS
  have hSLp : ∀ k ≤ n, MemLp (S k) (ENNReal.ofReal p) μ := fun k hk =>
    memLp_finsetSum _ fun j hj => hLp j (by simp at hj; omega)
  have hSm : ∀ k ≤ n, StronglyMeasurable[ℱ k] (S k) := fun k hk =>
    Finset.stronglyMeasurable_fun_sum _ fun j hj =>
      (hD j (by simp at hj; omega)).mono (ℱ.mono (by simp at hj; omega))
  set c : ℝ := 2 ^ (2 - p) with hc
  have hstep : ∀ k < n, ∫ ω, |S (k + 1) ω| ^ p ∂μ ≤
      ∫ ω, |S k ω| ^ p ∂μ + c * ∫ ω, |D (k + 1) ω| ^ p ∂μ := by
    intro k hk
    set g : Ω → ℝ := fun ω => Real.sign (S k ω) * |S k ω| ^ (p - 1) with hg
    have hgm : StronglyMeasurable[ℱ k] g := by
      have hm := (hSm k hk.le).measurable
      exact ((measurable_sign.comp hm).mul
        ((continuous_abs.measurable.comp hm).pow_const _)).stronglyMeasurable
    have hDLp := hLp (k + 1) (by omega)
    have hDint : Integrable (D (k + 1)) μ :=
      hDLp.integrable (by simpa using hp1)
    have hgD : Integrable (g * D (k + 1)) μ := by
      refine Integrable.mono' ((hint _ (hSLp k hk.le)).add (hint _ hDLp)) ?_ ?_
      · exact (hgm.mono (ℱ.le k)).aestronglyMeasurable.mul hDint.aestronglyMeasurable
      · exact Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs, g] using abs_sign_rpow_mul_le hp1 (S k ω) (D (k + 1) ω)
    have hzero : ∫ ω, g ω * D (k + 1) ω ∂μ = 0 :=
      integral_mul_eq_zero_of_condExp_eq_zero (ℱ.le k) hgm hgD hDint (hmean k hk)
    have hpt : ∀ ω, |S (k + 1) ω| ^ p ≤
        |S k ω| ^ p + p * (g ω * D (k + 1) ω) + c * |D (k + 1) ω| ^ p := by
      intro ω
      have h := abs_add_rpow_le hp1 hp2 (S k ω) (D (k + 1) ω)
      have e : S (k + 1) ω = S k ω + D (k + 1) ω := by
        simp only [S]; rw [sum_range_succ]
      rw [e]
      simp only [g]
      linarith
    have hI1 := hint _ (hSLp k hk.le)
    have hI2 : Integrable (fun ω => p * (g ω * D (k + 1) ω)) μ := hgD.const_mul p
    have hI3 : Integrable (fun ω => c * |D (k + 1) ω| ^ p) μ := (hint _ hDLp).const_mul c
    have hI12 : Integrable (fun ω => |S k ω| ^ p + p * (g ω * D (k + 1) ω)) μ := hI1.add hI2
    calc ∫ ω, |S (k + 1) ω| ^ p ∂μ
        ≤ ∫ ω, (|S k ω| ^ p + p * (g ω * D (k + 1) ω) + c * |D (k + 1) ω| ^ p) ∂μ :=
          integral_mono (hint _ (hSLp _ hk)) (hI12.add hI3) hpt
      _ = ∫ ω, |S k ω| ^ p ∂μ + p * ∫ ω, g ω * D (k + 1) ω ∂μ +
            c * ∫ ω, |D (k + 1) ω| ^ p ∂μ := by
          rw [integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul,
            integral_const_mul]
      _ = _ := by rw [hzero]; ring
  have hind : ∀ k ≤ n, ∫ ω, |S k ω| ^ p ∂μ ≤
      ∫ ω, |D 0 ω| ^ p ∂μ + c * ∑ j ∈ range k, ∫ ω, |D (j + 1) ω| ^ p ∂μ := by
    intro k
    induction k with
    | zero => intro _; simp [S]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      rw [sum_range_succ, mul_add]
      linarith
  exact ⟨hint _ (hSLp n le_rfl), hind n le_rfl⟩

/-- **For $1 \le p \le 2$, a finite measure, a filtration
$\mathcal F_0 \subseteq \mathcal F_1 \subseteq \cdots$ and $n \ge 1$ rewards
$X_0, \dots, X_{n-1}$ with finite moments of order $p$ such that each $X_k$ is
$\mathcal F_k$-measurable, has conditional mean $a$ given $\mathcal F_{k-1}$ for $k \ge 1$ and
satisfies $\mathbb E|X_k - a|^p \le M$, the average $\bar X$ satisfies
$\mathbb E|\bar X - a|^p \le 2^{2-p} M n^{1-p}$ and
$\mu(|\bar X - a| \ge t) \le 2^{2-p} M / (n^{p-1} t^p)$ for every $t > 0$.** Let $\mu$ be a
finite measure on a set $\Omega$, with integrals written $\mathbb E$, let
$(\mathcal F_k)_{k \ge 0}$ be a filtration of $\sigma$-algebras on $\Omega$, let $1 \le p \le 2$,
let $n \ge 1$, let $a$ and $M$ be real numbers, and let $X_0, \dots, X_{n-1}$ be real functions on
$\Omega$ with $\mathbb E|X_k|^p < \infty$ such that $X_k$ is $\mathcal F_k$-measurable,
$\mathbb E|X_k - a|^p \le M$ for $k \le n - 1$, and $\mathbb E[X_k \mid \mathcal F_{k-1}] = a$
almost everywhere for $1 \le k \le n - 1$. No condition is put on the mean of $X_0$. Let
$\bar X = \frac1n \sum_{k=0}^{n-1} X_k$. Then
$$
\mathbb E|\bar X - a|^p \le 2^{2-p} M n^{1-p},
$$
and for every $t > 0$ the set where $|\bar X - a| \ge t$ has measure at most
$2^{2-p} M / (n^{p-1} t^p)$; for a probability measure $\mu$, this is a bound on a probability.

Source: derived here. -/
theorem moment_mean_le [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    {p a M : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} (hn : 1 ≤ n)
    (hX : ∀ k < n, StronglyMeasurable[ℱ k] (X k))
    (hLp : ∀ k < n, MemLp (X k) (ENNReal.ofReal p) μ)
    (hmean : ∀ k, k + 1 < n → μ[X (k + 1) | ℱ k] =ᵐ[μ] fun _ => a)
    (hM : ∀ k < n, ∫ ω, |X k ω - a| ^ p ∂μ ≤ M) :
    ∫ ω, |(∑ k ∈ range n, X k ω) / n - a| ^ p ∂μ ≤ 2 ^ (2 - p) * M * (n : ℝ) ^ (1 - p) ∧
      ∀ t > 0, μ.real {ω | t ≤ |(∑ k ∈ range n, X k ω) / n - a|} ≤
        2 ^ (2 - p) * M / ((n : ℝ) ^ (p - 1) * t ^ p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : 0 < p := by linarith
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by positivity
  set D : ℕ → Ω → ℝ := fun k ω => X k ω - a with hDdef
  have hDm : ∀ k ≤ m, StronglyMeasurable[ℱ k] (D k) := fun k hk =>
    (hX k (by omega)).sub stronglyMeasurable_const
  have hDLp : ∀ k ≤ m, MemLp (D k) (ENNReal.ofReal p) μ := fun k hk =>
    (hLp k (by omega)).sub (memLp_const a)
  have hDmean : ∀ k < m, μ[D (k + 1) | ℱ k] =ᵐ[μ] 0 := by
    intro k hk
    have hXi : Integrable (X (k + 1)) μ := (hLp (k + 1) (by omega)).integrable (by simpa using hp1)
    have h1 := condExp_sub hXi (integrable_const a) (ℱ k)
    have h2 : μ[fun _ => a | ℱ k] = fun _ => a := condExp_const (ℱ.le k) a
    filter_upwards [h1, hmean k (by omega)] with ω h1ω h3ω
    have e : D (k + 1) = X (k + 1) - fun _ => a := rfl
    rw [e, h1ω, Pi.sub_apply, h3ω, h2]
    simp
  obtain ⟨hint, hsum⟩ := moment_sum_le hp1 hp2 hDm hDLp hDmean
  set c : ℝ := 2 ^ (2 - p) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (by linarith)
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _).trans
    (hM 0 (by omega))
  have hsumM : ∑ k ∈ range m, ∫ ω, |D (k + 1) ω| ^ p ∂μ ≤ m * M := by
    calc _ ≤ ∑ k ∈ range m, M := sum_le_sum fun k hk => hM (k + 1) (by simp at hk; omega)
      _ = m * M := by simp
  have hbound : ∫ ω, |∑ k ∈ range (m + 1), D k ω| ^ p ∂μ ≤ c * M * N := by
    have h0 : ∫ ω, |D 0 ω| ^ p ∂μ ≤ M := hM 0 (by omega)
    have hNm : N = m + 1 := by simp [N]
    rw [hNm]
    nlinarith [mul_le_mul_of_nonneg_left hsumM (by positivity : (0 : ℝ) ≤ c)]
  have hY : ∀ ω, |(∑ k ∈ range (m + 1), X k ω) / N - a| ^ p =
      |∑ k ∈ range (m + 1), D k ω| ^ p / N ^ p := by
    intro ω
    have e : (∑ k ∈ range (m + 1), X k ω) / N - a = (∑ k ∈ range (m + 1), D k ω) / N := by
      simp only [D, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
      simp [N]; ring
    rw [e, abs_div, abs_of_pos hN0, Real.div_rpow (abs_nonneg _) hN0.le]
  have hNp : 0 < N ^ p := Real.rpow_pos_of_pos hN0 p
  have hmom : ∫ ω, |(∑ k ∈ range (m + 1), X k ω) / N - a| ^ p ∂μ ≤ c * M * N ^ (1 - p) := by
    simp_rw [hY]
    rw [integral_div, div_le_iff₀ hNp, mul_assoc, ← Real.rpow_add hN0]
    simpa using hbound
  refine ⟨hmom, fun t ht => ?_⟩
  have hYint : Integrable (fun ω => |(∑ k ∈ range (m + 1), X k ω) / N - a| ^ p) μ := by
    simp_rw [hY]; exact hint.div_const _
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) p) hYint (t ^ p)
  have hset : {ω | t ^ p ≤ |(∑ k ∈ range (m + 1), X k ω) / N - a| ^ p} =
      {ω | t ≤ |(∑ k ∈ range (m + 1), X k ω) / N - a|} := by
    ext ω
    exact Real.rpow_le_rpow_iff ht.le (abs_nonneg _) hp0
  rw [hset] at hmk
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have e : N ^ (1 - p) = 1 / N ^ (p - 1) := by
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hN0.le, one_div]
  rw [e] at hmom
  rw [le_div_iff₀ (by positivity)]
  have hNp1 : 0 < N ^ (p - 1) := Real.rpow_pos_of_pos hN0 _
  have h3 : t ^ p * μ.real {ω | t ≤ |(∑ k ∈ range (m + 1), X k ω) / N - a|} ≤
      c * M * (1 / N ^ (p - 1)) := hmk.trans hmom
  calc μ.real {ω | t ≤ |(∑ k ∈ range (m + 1), X k ω) / N - a|} * (N ^ (p - 1) * t ^ p)
      = (t ^ p * μ.real {ω | t ≤ |(∑ k ∈ range (m + 1), X k ω) / N - a|}) * N ^ (p - 1) := by
        ring
    _ ≤ c * M * (1 / N ^ (p - 1)) * N ^ (p - 1) := mul_le_mul_of_nonneg_right h3 hNp1.le
    _ = c * M := by field_simp

-- The weight `1 / n` lies in `[0, 1]` for every natural number `n`, with `1 / 0 = 0`.
private lemma inv_nat_mem_Icc (n : ℕ) : 0 ≤ (1 : ℝ) / n ∧ (1 : ℝ) / n ≤ 1 :=
  ⟨by positivity, by simpa using Nat.cast_inv_le_one (α := ℝ) n⟩

/-- **The law of a rare large value.** For a natural number $n$ and a real number $p$, the
measure on $\mathbb R$ with mass $1 - 1/n$ at $0$ and mass $1/n$ at $n^{1/p}$, where $1/0 = 0$;
for $n = 0$ all its mass is at $0$.

Source: introduced here. -/
noncomputable def rareValueLaw (n : ℕ) (p : ℝ) : Measure ℝ :=
  bernoulliMeasure ((n : ℝ) ^ (1 / p)) 0
    ⟨1 / n, by positivity, by simpa using Nat.cast_inv_le_one (α := ℝ) n⟩

/-- **The law of a rare large value is a probability measure.** For every natural number $n$
and every real number $p$, the measure on $\mathbb R$ with mass $1 - 1/n$ at $0$ and mass $1/n$
at $n^{1/p}$, where $1/0 = 0$, has total mass $1$.

Source: derived here. -/
instance isProbabilityMeasure_rareValueLaw (n : ℕ) (p : ℝ) :
    IsProbabilityMeasure (rareValueLaw n p) := by
  unfold rareValueLaw; infer_instance

-- The integral of a function against the law: the weights times the two values.
private lemma integral_rareValueLaw (n : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂rareValueLaw n p = (1 - 1 / n) * f 0 + 1 / n * f ((n : ℝ) ^ (1 / p)) := by
  rw [rareValueLaw, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, add_comm]

/-- **For $n \ge 1$ and $p > 0$, a real random variable $X$ with value $0$ with probability
$1 - 1/n$ and value $n^{1/p}$ with probability $1/n$ has $\mathbb E|X|^p = 1$, mean
$h = n^{1/p}/n = n^{-(p-1)/p}$ and $\mathbb E|X - h|^p = (1 - 1/n)^p + (1 - 1/n) n^{1-p}$, which
is at most $2$ for $p \ge 1$.** Let $n \ge 1$ be an integer, let $p > 0$, and let $P_1$ be the
law on $\mathbb R$ with mass $1 - 1/n$ at $0$ and mass $1/n$ at $n^{1/p}$. Then
$\int |x|^p \, dP_1(x) = 1$, $\int x \, dP_1(x) = h$ with $h = n^{1/p}/n = n^{-(p-1)/p}$, and
$$
\int |x - h|^p \, dP_1(x) = (1 - 1/n)^p + (1 - 1/n) n^{1-p},
$$
which is at most $2$ when $p \ge 1$.

Source: derived here. -/
theorem rareValueLaw_moments {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    let h := (n : ℝ) ^ (1 / p) / n
    ∫ x, |x| ^ p ∂rareValueLaw n p = 1 ∧ ∫ x, x ∂rareValueLaw n p = h ∧
      h = (n : ℝ) ^ (-(p - 1) / p) ∧
      ∫ x, |x - h| ^ p ∂rareValueLaw n p = (1 - 1 / n) ^ p + (1 - 1 / n) * (n : ℝ) ^ (1 - p) ∧
      (1 ≤ p → ∫ x, |x - h| ^ p ∂rareValueLaw n p ≤ 2) := by
  intro h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set v : ℝ := (n : ℝ) ^ (1 / p) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hn0 _
  have hvp : v ^ p = n := by
    rw [hv, ← Real.rpow_mul hn0.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hh0 : 0 < h := div_pos hv0 hn0
  have hhp : h ^ p = (n : ℝ) ^ (1 - p) := by
    rw [Real.div_rpow hv0.le hn0.le, hvp, Real.rpow_sub hn0, Real.rpow_one]
  have hw : 0 ≤ 1 - 1 / (n : ℝ) := by linarith [(inv_nat_mem_Icc n).2]
  have hcentral : ∫ x, |x - h| ^ p ∂rareValueLaw n p =
      (1 - 1 / n) ^ p + (1 - 1 / n) * (n : ℝ) ^ (1 - p) := by
    rw [integral_rareValueLaw]
    have e1 : |0 - h| = h := by rw [zero_sub, abs_neg, abs_of_pos hh0]
    have e2 : v - h = v * (1 - 1 / n) := by simp only [h, ← hv]; field_simp
    rw [e1, e2, abs_of_nonneg (mul_nonneg hv0.le hw), Real.mul_rpow hv0.le hw, hvp, hhp]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hcentral, fun hp1 => ?_⟩
  · rw [integral_rareValueLaw, abs_zero, Real.zero_rpow hp.ne', abs_of_pos hv0, hvp]
    field_simp
    ring
  · rw [integral_rareValueLaw]; simp only [h, ← hv]; ring
  · simp only [h, ← hv]
    rw [hv, ← Real.rpow_sub_one hn0.ne']
    congr 1
    field_simp
    ring
  · rw [hcentral]
    have h1 : (1 - 1 / (n : ℝ)) ^ p ≤ 1 :=
      Real.rpow_le_one hw (by linarith [(inv_nat_mem_Icc n).1]) hp.le
    have h2 : (n : ℝ) ^ (1 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have h3 : (1 - 1 / (n : ℝ)) ≤ 1 := by linarith [(inv_nat_mem_Icc n).1]
    nlinarith [Real.rpow_nonneg hn0.le (1 - p)]

-- For `n ≥ 2`, `(1 - 1 / n) ^ n ≥ 1 / 4`.
private lemma one_sub_inv_pow_ge {n : ℕ} (hn : 2 ≤ n) : 1 / 4 ≤ (1 - 1 / n : ℝ) ^ n := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
  · norm_num
  · norm_num
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have e : (1 - 1 / ((k + 1 : ℕ) : ℝ)) = k / (k + 1) := by push_cast; field_simp; ring
  rw [e, pow_succ]
  have hexp : ((k + 1) / k : ℝ) ^ k ≤ Real.exp 1 := by
    have h1 : (k + 1) / k ≤ Real.exp (1 / k) := by
      have := Real.add_one_le_exp (1 / (k : ℝ))
      rw [show (k + 1) / (k : ℝ) = 1 / k + 1 by field_simp; ring]
      exact this
    calc ((k + 1) / k : ℝ) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hinv : (k / (k + 1) : ℝ) ^ k = 1 / ((k + 1) / k) ^ k := by
    rw [div_pow, div_pow, one_div_div]
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < ((k + 1) / k : ℝ) ^ k := by positivity
  have hfrac : (3 : ℝ) / 4 ≤ k / (k + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hA : 1 / 3 ≤ (k / (k + 1) : ℝ) ^ k := by
    rw [hinv, div_le_div_iff₀ (by norm_num) hpos]; linarith
  nlinarith

/-- **For $n \ge 2$ draws and every real $p$, every deterministic estimate of the mean misses the
mean by at least $h/2$ with probability $1$ under the point mass at $0$ or with probability at least
$(1 - 1/n)^n \ge 1/4$ under the law with mass $1 - 1/n$ at $0$ and $1/n$ at $n^{1/p}$, whose mean is
$h = n^{1/p}/n$.** Let $n \ge 2$ be an integer and $p$ a real number, let $P_0$ be the point mass at
$0$ and $P_1$ the law on $\mathbb R$ with mass $1 - 1/n$ at $0$ and mass $1/n$ at $n^{1/p}$, whose
mean is $h = n^{1/p}/n$, and let $P_0^n$ and $P_1^n$ be the laws on $\mathbb R^n$ of $n$ independent
draws from $P_0$ and from $P_1$. Then $(1 - 1/n)^n \ge 1/4$, and for every function
$\hat m : \mathbb R^n \to \mathbb R$ (an estimate of the mean from the $n$ draws), either
$P_0^n(|\hat m - 0| \ge h/2) = 1$ or $P_1^n(|\hat m - h| \ge h/2) \ge (1 - 1/n)^n$. When $\hat m$ is
not measurable, the measure of a set is its outer measure. For $p = 0$ the convention is $1/0 = 0$,
so that $n^{1/p} = 1$ and $h = 1/n$.

Source: derived here. For measurable $\hat m$, the alternative for the two probabilities also
follows from the bound for the test of two laws $\mu$ and $\nu$ that rejects $\mu$ on an event $A$,
$1 - \mathrm{TV}(\mu, \nu) \le \mu(A) + \nu(A^c)$, since the total variation of $P_0^n$ and $P_1^n$
is $1 - (1 - 1/n)^n$ and $P_0^n$ is a point mass: Y. Polyanskiy and Y. Wu, Information Theory: From
Coding to Learning (Cambridge University Press, 2025), Theorem 7.7(a), eq. (7.19) (not read;
unverified). -/
theorem two_laws_lower_bound {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (T : (Fin n → ℝ) → ℝ) :
    let h := (n : ℝ) ^ (1 / p) / n
    1 / 4 ≤ (1 - 1 / n : ℝ) ^ n ∧
      ((Measure.pi fun _ : Fin n => Measure.dirac (0 : ℝ)).real {x | h / 2 ≤ |T x|} = 1 ∨
        (1 - 1 / n : ℝ) ^ n ≤
          (Measure.pi fun _ : Fin n => rareValueLaw n p).real {x | h / 2 ≤ |T x - h|}) := by
  intro h
  refine ⟨one_sub_inv_pow_ge hn, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv0 : (0 : ℝ) < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn0 _
  have hh0 : 0 < h := div_pos hv0 hn0
  set z : Fin n → ℝ := fun _ => 0 with hz
  by_cases hT : h / 2 ≤ |T z|
  · left
    have hsub : {z} ⊆ {x | h / 2 ≤ |T x|} := by simpa using hT
    have h1 : (Measure.pi fun _ : Fin n => Measure.dirac (0 : ℝ)).real {z} = 1 := by
      simp [measureReal_def, z]
    exact le_antisymm measureReal_le_one (h1 ▸ measureReal_mono hsub)
  · right
    push Not at hT
    have hT' : h / 2 ≤ |T z - h| := by
      have := abs_sub_abs_le_abs_sub h (T z)
      rw [abs_of_pos hh0, abs_sub_comm] at this
      linarith
    have hsub : {z} ⊆ {x | h / 2 ≤ |T x - h|} := by simpa using hT'
    have hzero : (rareValueLaw n p).real {0} = 1 - 1 / n := by
      rw [rareValueLaw, bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton 0)
        (by simpa using hv0.ne') (Set.mem_singleton 0)]
    have h1 : (Measure.pi fun _ : Fin n => rareValueLaw n p).real {z} = (1 - 1 / n) ^ n := by
      rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      simp only [z, ← measureReal_def, hzero, prod_const, card_univ, Fintype.card_fin]
    exact h1 ▸ measureReal_mono hsub

end MathlibExt.Probability.Moments.SumsWithFiniteLowMoment
