/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import MathlibExt.Probability.FiniteProbability

/-!
# Running normalization of targets with an output-preserving last layer

When the size of the targets of a regression changes by orders of magnitude during training, one
remedy keeps a running mean $\mu$ and a running second moment $\nu$ of the targets with a step $0 <
b < 1$, trains the network on the normalized targets $(y - \mu)/\sigma$ with $\sigma^2 = \nu -
\mu^2$, and outputs $\sigma(\langle w, x\rangle + c) + \mu$ from the features $x$ of its last layer.
When a new target moves the statistics to $\mu'$ and $\sigma' \ne 0$, the last layer can be rescaled
so that the outputs do not change. This file asks how large a normalized target can be and what the
rescaled layer learns.

* `meanUpdate`, `momentUpdate`: the running mean $(1 - b)\mu + b y$ and the running second moment
  $(1 - b)\nu + b y^2$ after a target $y$.
* `scaledLayer`: the output $s(\langle w, x\rangle + c) + m$ of an affine last layer with a scale
  $s$ and a shift $m$.
* `running_variance`: the new variance is $(1 - b)(\sigma^2 + b(y - \mu)^2)$, nonnegative for
  $0 \le b \le 1$ when $\nu \ge \mu^2$.
* `deviation_of_an_atom`: for nonnegative weights $w_j$ of sum $1$, a point $x_i$ satisfies
  $w_i(x_i - m)^2 \le (1 - w_i)V$ for the weighted mean $m$ and variance $V$, with equality exactly
  when the other points of positive weight are equal.
* `normalized_target_le`: for $0 < b \le 1$ and $\nu \ge \mu^2$, with $\sigma' = \sqrt{\nu' -
  \mu'^2}$, the absolute normalized target $|y - \mu'|/\sigma'$ is at most $\sqrt{(1 - b)/b}$, with
  a quotient by $0$ read as $0$, and equality holds for $0 < b < 1$ exactly when $\nu = \mu^2$ and
  $y \ne \mu$.
* `rescaled_layer`: for $\sigma' \ne 0$, the weights $(\sigma/\sigma')w$ and the bias
  $(\sigma c + \mu - \mu')/\sigma'$ keep every output, and they are the only ones that keep the
  outputs on a set of inputs whose affine span is the whole space.
* `normalized_step`: for fixed $\sigma' \ne 0$ and $\mu'$, a gradient step of size $\eta$ on the
  weights and the bias for half the sum of the squared errors of the normalized targets of a finite
  batch changes the output at $x'$ by $-\eta\sum_k (f(x_k) - y_k)(\langle x_k, x'\rangle + 1)$,
  where $f$ is the output before the step. For fixed features, the normalization enters this change
  only through the outputs before the step.
* `feature_gradient`: for $\sigma' \ne 0$, the derivative of the normalized squared error in the
  features is that of the squared error of the outputs divided by $\sigma'^2$.

**Reading.** Start from a state with $\nu \ge \mu^2$ and a step $0 < b \le 1$. A new target,
normalized with the statistics that already include it, is never larger than $\sqrt{(1 - b)/b}$ in
absolute value, a quotient by $0$ being read as $0$, whatever its size: the bound is $1$ for $b =
1/2$ and $\sqrt{99}$ for $b = 1/100$. For $0 < b < 1$ it is reached only by the first target that
differs from $\mu$ after a state of variance $0$. For $\sigma' \ne 0$, after the rescaling that
keeps the outputs, hold the features and the statistics fixed. One gradient step of size $\eta$ on
the weights and the bias for half the sum of the squared errors of the normalized targets changes
the outputs exactly as the same step on the raw targets does for an affine layer without
normalization with the same outputs before the step. The derivative of the half squared error in the
features is divided by $\sigma'^2$. By the chain rule, the same factor applies to the gradient of
this error through differentiable lower layers when the targets and the statistics are held fixed
(not formalized). Not claimed: the convergence of training, steps of adaptive optimizers, and the
effect on the layers below beyond this factor.

## References

* H. van Hasselt, A. Guez, M. Hessel, V. Mnih and D. Silver, *Learning values across many orders
  of magnitude*, NeurIPS 2016 (not read; unverified).
* P. A. Samuelson, *How Deviant Can You Be?*, Journal of the American Statistical Association 63
  (1968) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.RunningTargetScale

open MathlibExt.Probability.FiniteProbability (expectation variance)
open scoped RealInnerProductSpace

/-- **Running mean after one target.** For real numbers $b$, $\mu$ and $y$, the new running mean is
$(1 - b)\mu + b y$. For $0 \le b \le 1$ it is a convex combination of the previous mean and the new
target.

Source: the running mean of the targets, updated with a step, is from H. van Hasselt, A. Guez, M.
Hessel, V. Mnih and D. Silver, *Learning values across many orders of magnitude*, NeurIPS 2016 (not
read; unverified); here $b$, $\mu$ and $y$ are any real numbers. -/
noncomputable def meanUpdate (b μ y : ℝ) : ℝ := (1 - b) * μ + b * y

/-- **Running second moment after one target.** For real numbers $b$, $\nu$ and $y$, the new running
second moment is $(1 - b)\nu + b y^2$. For $0 \le b \le 1$ it is a convex combination of the
previous second moment and the square of the new target.

Source: the running second moment of the targets, updated with a step, is from H. van Hasselt, A.
Guez, M. Hessel, V. Mnih and D. Silver, *Learning values across many orders of magnitude*, NeurIPS
2016 (not read; unverified); here $b$, $\nu$ and $y$ are any real numbers. -/
noncomputable def momentUpdate (b ν y : ℝ) : ℝ := (1 - b) * ν + b * y ^ 2

/-- **Output of an affine last layer with a scale and a shift.** Let $E$ be a real inner product
space of features. For weights $w \in E$ and a real bias $c$, scale $s$ and shift $m$, the affine
output at the features $x \in E$ is $s(\langle w, x\rangle + c) + m$.

Source: the last layer with a scale and a shift of its output is from H. van Hasselt, A. Guez, M.
Hessel, V. Mnih and D. Silver, *Learning values across many orders of magnitude*, NeurIPS 2016 (not
read; unverified); here with one output, any real scale and shift, and features in any real inner
product space. -/
noncomputable def scaledLayer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s m : ℝ) (w : E) (c : ℝ) (x : E) : ℝ :=
  s * (⟪w, x⟫ + c) + m

/-- **For a step $b$ and a running state $(\mu, \nu)$, the running variance after a target $y$ is
$(1 - b)(\nu - \mu^2 + b(y - \mu)^2)$, which is nonnegative when $0 \le b \le 1$ and
$\nu \ge \mu^2$.** Let $b$, $\mu$, $\nu$ and $y$ be real numbers, $\mu' = (1 - b)\mu + b y$ and
$\nu' = (1 - b)\nu + b y^2$. Then:

1. $\nu' - \mu'^2 = (1 - b)\bigl(\nu - \mu^2 + b(y - \mu)^2\bigr)$;
2. $y - \mu' = (1 - b)(y - \mu)$;
3. if $0 \le b \le 1$ and $\mu^2 \le \nu$, then $\nu' - \mu'^2 \ge 0$.

Source: the running mean and second moment are those of H. van Hasselt, A. Guez, M. Hessel, V. Mnih
and D. Silver, *Learning values across many orders of magnitude*, NeurIPS 2016 (not read;
unverified). Derived here: items 1 to 3, with their proofs. -/
theorem running_variance (b μ ν y : ℝ) :
    momentUpdate b ν y - meanUpdate b μ y ^ 2 = (1 - b) * (ν - μ ^ 2 + b * (y - μ) ^ 2) ∧
    y - meanUpdate b μ y = (1 - b) * (y - μ) ∧
    (0 ≤ b → b ≤ 1 → μ ^ 2 ≤ ν → 0 ≤ momentUpdate b ν y - meanUpdate b μ y ^ 2) := by
  have h1 : momentUpdate b ν y - meanUpdate b μ y ^ 2 =
      (1 - b) * (ν - μ ^ 2 + b * (y - μ) ^ 2) := by
    simp only [momentUpdate, meanUpdate]
    ring
  refine ⟨h1, by simp only [meanUpdate]; ring, fun hb0 hb1 hμν => ?_⟩
  rw [h1]
  have h2 : 0 ≤ 1 - b := by linarith
  have h3 : 0 ≤ ν - μ ^ 2 + b * (y - μ) ^ 2 := by
    have : 0 ≤ b * (y - μ) ^ 2 := mul_nonneg hb0 (sq_nonneg _)
    linarith
  exact mul_nonneg h2 h3

/-- **For nonnegative weights $w_j$ of sum $1$ on finitely many points $x_j$, with mean $m$ and
variance $V$, every point satisfies $w_i(x_i - m)^2 \le (1 - w_i)V$, with equality exactly when
the other points of positive weight are equal, and $|x_i - m| \le \sqrt{(1 - w_i)/w_i}\,\sqrt V$
when $w_i > 0$.** Let $x_j$ be real numbers indexed by a finite set, $w_j \ge 0$ weights with
$\sum_j w_j = 1$, $m = \sum_j w_j x_j$ and $V = \sum_j w_j (x_j - m)^2$, and let $i$ be an index.
Then:

1. $w_i (x_i - m)^2 \le (1 - w_i) V$;
2. equality holds in item 1 if and only if there is a number $c$ with $x_j = c$ for every
   $j \ne i$ with $w_j \ne 0$;
3. if $w_i > 0$, then $|x_i - m| \le \sqrt{(1 - w_i)/w_i}\,\sqrt V$.

Source: for $n$ points with equal weights $1/n$, the bound $|x_i - m| \le \sqrt{n - 1}\,\sqrt V$ of
items 1 and 3 is known: P. A. Samuelson, *How Deviant Can You Be?*, Journal of the American
Statistical Association 63 (1968) (not read; unverified). For other weights and $x_i \ne m$, item 1
also follows from the one-sided bounds $\Pr(\pm(X - \mathbb{E} X) \ge t) \le V/(V + t^2)$, for a
random variable $X$ with variance $V$, at $t = |x_i - m|$. Derived here: item 2 for unequal weights,
with its proof, and a proof of items 1 and 3 by finite sums. -/
theorem deviation_of_an_atom {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (x : ι → ℝ) (i : ι) :
    w i * (x i - expectation w x) ^ 2 ≤ (1 - w i) * variance w x ∧
    (w i * (x i - expectation w x) ^ 2 = (1 - w i) * variance w x ↔
      ∃ c, ∀ j, j ≠ i → w j ≠ 0 → x j = c) ∧
    (0 < w i → |x i - expectation w x| ≤ √((1 - w i) / w i) * √(variance w x)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = expectation w x := ⟨_, rfl⟩
  have hV : variance w x = ∑ j, w j * (x j - m) ^ 2 := by
    rw [MathlibExt.Probability.FiniteProbability.variance, ← hm]
    rfl
  rw [← hm]
  have hZ : ∑ j, w j * (x j - m) = 0 := by
    have e : ∑ j, w j * (x j - m) = ∑ j, w j * x j - m * ∑ j, w j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hw1, hm, MathlibExt.Probability.FiniteProbability.expectation]
    ring
  set s := Finset.univ.erase i with hs
  have hsplit : ∀ f : ι → ℝ, ∑ j, f j = f i + ∑ j ∈ s, f j := fun f =>
    (Finset.add_sum_erase _ f (Finset.mem_univ i)).symm
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ j ∈ s, w j := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ s, w j * (x j - m) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ s, w j * (x j - m) := ⟨_, rfl⟩
  have hR1 : R = 1 - w i := by
    have := hsplit w
    rw [hR]
    linarith
  have hT1 : T = -(w i * (x i - m)) := by
    have := hsplit (fun j => w j * (x j - m))
    rw [hT]
    linarith
  have hV1 : variance w x = w i * (x i - m) ^ 2 + S := by
    rw [hV, hS]
    exact hsplit _
  have hL : ∑ j ∈ s, ∑ k ∈ s, w j * w k * ((x j - m) - (x k - m)) ^ 2 =
      2 * (R * S - T ^ 2) := by
    have e : ∀ j k, w j * w k * ((x j - m) - (x k - m)) ^ 2 =
        w k * (w j * (x j - m) ^ 2) + w j * (w k * (x k - m) ^ 2) -
          2 * (w j * (x j - m)) * (w k * (x k - m)) := fun j k => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← hR, ← hS, ← hT]
    ring
  have key : (1 - w i) * variance w x - w i * (x i - m) ^ 2 = R * S - T ^ 2 := by
    rw [hV1, hT1, hR1]
    ring
  have hterm : ∀ j k, 0 ≤ w j * w k * ((x j - m) - (x k - m)) ^ 2 := fun j k =>
    mul_nonneg (mul_nonneg (hw j) (hw k)) (sq_nonneg _)
  have hnn : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, w j * w k * ((x j - m) - (x k - m)) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hterm j k
  have hineq : w i * (x i - m) ^ 2 ≤ (1 - w i) * variance w x := by linarith
  refine ⟨hineq, ⟨fun heq => ?_, fun ⟨c, hc⟩ => ?_⟩, fun hpos => ?_⟩
  · have h0 : ∑ j ∈ s, ∑ k ∈ s, w j * w k * ((x j - m) - (x k - m)) ^ 2 = 0 := by linarith
    have h0' : ∀ j ∈ s, ∀ k ∈ s, w j * w k * ((x j - m) - (x k - m)) ^ 2 = 0 := by
      intro j hj k hk
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => hterm j k).1 h0 j hj
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm j k).1 hj0 k hk
    by_cases hex : ∃ j₀ ∈ s, w j₀ ≠ 0
    · obtain ⟨j₀, hj₀, hw₀⟩ := hex
      refine ⟨x j₀, fun j hji hwj => ?_⟩
      have hj : j ∈ s := Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩
      have hz := h0' j hj j₀ hj₀
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h (mul_ne_zero hwj hw₀)
      · have := pow_eq_zero_iff (two_ne_zero) |>.1 h
        linarith
    · push Not at hex
      exact ⟨0, fun j hji hwj => absurd (hex j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩)) hwj⟩
  · have h0 : ∑ j ∈ s, ∑ k ∈ s, w j * w k * ((x j - m) - (x k - m)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
      have hji := (Finset.mem_erase.1 hj).1
      have hki := (Finset.mem_erase.1 hk).1
      by_cases hwj : w j = 0
      · simp [hwj]
      by_cases hwk : w k = 0
      · simp [hwk]
      rw [hc j hji hwj, hc k hki hwk]
      ring
    linarith
  · have hwi1 : w i ≤ 1 := by
      have := hsplit w
      have : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg fun j _ => hw j
      linarith
    have hsq : (x i - m) ^ 2 ≤ (1 - w i) / w i * variance w x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    calc |x i - m| ≤ √((1 - w i) / w i * variance w x) := Real.abs_le_sqrt hsq
      _ = √((1 - w i) / w i) * √(variance w x) :=
        Real.sqrt_mul (div_nonneg (by linarith) hpos.le) _

/-- **For a step $0 \le b \le 1$ and a running state with $\nu \ge \mu^2$, a new target $y$
satisfies $b(y - \mu')^2 \le (1 - b)\sigma'^2$ for the new mean $\mu'$ and variance $\sigma'^2$;
for $b > 0$ the normalized target $|y - \mu'|/\sigma'$ is at most $\sqrt{(1 - b)/b}$, with
equality for $0 < b < 1$ exactly when $\nu = \mu^2$ and $y \ne \mu$.** Let $b$, $\mu$, $\nu$ and
$y$ be real numbers with $0 \le b \le 1$ and $\mu^2 \le \nu$, let $\mu' = (1 - b)\mu + b y$,
$\nu' = (1 - b)\nu + b y^2$ and $\sigma' = \sqrt{\nu' - \mu'^2}$. A quotient by $0$ is read as
$0$, so the normalized target is $0$ when $\sigma' = 0$. Then:

1. $b(y - \mu')^2 \le (1 - b)(\nu' - \mu'^2)$;
2. if $b > 0$, then $|y - \mu'|/\sigma' \le \sqrt{(1 - b)/b}$;
3. if $0 < b < 1$, then $|y - \mu'|/\sigma' = \sqrt{(1 - b)/b}$ if and only if $\nu = \mu^2$ and
   $y \ne \mu$.

Source: the bound $\sqrt{(1 - b)/b}$ of item 2 for $b > 0$ and positive updated standard deviation
$\sigma'$ is known: H. van Hasselt, A. Guez, M. Hessel, V. Mnih and D. Silver, *Learning values
across many orders of magnitude*, NeurIPS 2016 (not read; unverified); for $b > 0$ and $\sigma' >
0$, item 1 is that bound squared with denominators cleared. For $b = 0$, item 1 is nonnegativity of
the previous variance. Derived here: items 1 and 2 when $\sigma' = 0$, with the quotient read as
$0$, and item 3, with their proofs. -/
theorem normalized_target_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {μ ν : ℝ} (hμν : μ ^ 2 ≤ ν)
    (y : ℝ) :
    b * (y - meanUpdate b μ y) ^ 2 ≤ (1 - b) * (momentUpdate b ν y - meanUpdate b μ y ^ 2) ∧
    (0 < b → |y - meanUpdate b μ y| / √(momentUpdate b ν y - meanUpdate b μ y ^ 2) ≤
      √((1 - b) / b)) ∧
    (0 < b → b < 1 →
      (|y - meanUpdate b μ y| / √(momentUpdate b ν y - meanUpdate b μ y ^ 2) = √((1 - b) / b) ↔
        ν = μ ^ 2 ∧ y ≠ μ)) := by
  obtain ⟨h1, h2, h3⟩ := running_variance b μ ν y
  have hV0 := h3 hb0 hb1 hμν
  generalize hV : momentUpdate b ν y - meanUpdate b μ y ^ 2 = V at h1 hV0 ⊢
  generalize hD : y - meanUpdate b μ y = D at h2 ⊢
  have key : (1 - b) * V - b * D ^ 2 = (1 - b) ^ 2 * (ν - μ ^ 2) := by
    rw [h1, h2]
    ring
  have hkey0 : 0 ≤ (1 - b) ^ 2 * (ν - μ ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have item1 : b * D ^ 2 ≤ (1 - b) * V := by linarith
  have item2 : 0 < b → |D| / √V ≤ √((1 - b) / b) := by
    intro hb
    rcases eq_or_lt_of_le (Real.sqrt_nonneg V) with h0 | hpos
    · rw [← h0, div_zero]
      exact Real.sqrt_nonneg _
    · rw [div_le_iff₀ hpos]
      have hsq : D ^ 2 ≤ (1 - b) / b * V := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        linarith
      calc |D| ≤ √((1 - b) / b * V) := Real.abs_le_sqrt hsq
        _ = √((1 - b) / b) * √V := Real.sqrt_mul (div_nonneg (by linarith) hb.le) V
  refine ⟨item1, item2, fun hb hb1' => ⟨fun heq => ?_, fun ⟨hs, hy⟩ => ?_⟩⟩
  · have hc : 0 < (1 - b) / b := div_pos (by linarith) hb
    have hcs : 0 < √((1 - b) / b) := Real.sqrt_pos.2 hc
    have hsV : √V ≠ 0 := by
      intro h
      rw [h, div_zero] at heq
      exact hcs.ne' heq.symm
    have hVpos : 0 < V := by
      rcases eq_or_lt_of_le hV0 with h | h
      · exact absurd (by rw [← h, Real.sqrt_zero]) hsV
      · exact h
    have hsq : D ^ 2 / V = (1 - b) / b := by
      have := congrArg (· ^ 2) heq
      rwa [div_pow, sq_abs, Real.sq_sqrt hV0, Real.sq_sqrt hc.le] at this
    have hbD : b * D ^ 2 = (1 - b) * V := by
      field_simp at hsq
      linarith
    have h0 : (1 - b) ^ 2 * (ν - μ ^ 2) = 0 := by linarith
    have hb2 : (1 - b) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hs : ν - μ ^ 2 = 0 := (mul_eq_zero.1 h0).resolve_left hb2
    refine ⟨by linarith, fun hy => ?_⟩
    have hD0 : D = 0 := by rw [h2, hy]; ring
    rw [hD0, abs_zero, zero_div] at heq
    exact hcs.ne' heq.symm
  · have hd : y - μ ≠ 0 := fun h => hy (by linarith)
    have hb' : 1 - b ≠ 0 := by linarith
    have hVeq : V = (1 - b) * b * (y - μ) ^ 2 := by
      rw [h1, hs]
      ring
    have hl : 0 ≤ |D| / √V := by positivity
    have hsq : (|D| / √V) ^ 2 = (1 - b) / b := by
      rw [div_pow, sq_abs, Real.sq_sqrt hV0, h2, hVeq]
      field_simp
    rw [← hsq, Real.sqrt_sq hl]

/-- **For a last layer with output $\sigma(\langle w, x\rangle + c) + \mu$ and new statistics
$\mu'$ and $\sigma' \ne 0$, the weights $(\sigma/\sigma')w$ and the bias
$(\sigma c + \mu - \mu')/\sigma'$ give the same output after the scale $\sigma'$ and the shift
$\mu'$ at every input, and they are the only ones that do so on a set of inputs whose affine
span is the whole space.** Let $E$ be a real inner product space, $w \in E$, $c$, $\sigma$, $\mu$
and $\mu'$ real numbers and $\sigma' \ne 0$. Let $\tilde w = (\sigma/\sigma')w$ and
$\tilde c = (\sigma c + \mu - \mu')/\sigma'$. Then:

1. $\sigma'(\langle \tilde w, x\rangle + \tilde c) + \mu' = \sigma(\langle w, x\rangle + c) + \mu$
   for every $x \in E$;
2. if $S \subseteq E$ is a set whose affine span is $E$, and $v \in E$ and $d \in \mathbb{R}$
   satisfy $\sigma'(\langle v, x\rangle + d) + \mu' = \sigma(\langle w, x\rangle + c) + \mu$ for
   every $x \in S$, then $v = \tilde w$ and $d = \tilde c$.

Source: item 1, the rescaling of the last layer that keeps its outputs when the statistics change,
is known: H. van Hasselt, A. Guez, M. Hessel, V. Mnih and D. Silver, *Learning values across many
orders of magnitude*, NeurIPS 2016 (not read; unverified). Derived here: item 2, with its proof. -/
theorem rescaled_layer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ μ σ' μ' : ℝ} (hσ' : σ' ≠ 0) (w : E) (c : ℝ) :
    (∀ x, scaledLayer σ' μ' ((σ / σ') • w) ((σ * c + μ - μ') / σ') x = scaledLayer σ μ w c x) ∧
    ∀ S : Set E, affineSpan ℝ S = ⊤ → ∀ (v : E) (d : ℝ),
      (∀ x ∈ S, scaledLayer σ' μ' v d x = scaledLayer σ μ w c x) →
      v = (σ / σ') • w ∧ d = (σ * c + μ - μ') / σ' := by
  have h1 : ∀ x, scaledLayer σ' μ' ((σ / σ') • w) ((σ * c + μ - μ') / σ') x =
      scaledLayer σ μ w c x := by
    intro x
    simp only [scaledLayer, real_inner_smul_left]
    field_simp
    ring
  refine ⟨h1, fun S hS v d hagree => ?_⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = (σ / σ') • w := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = (σ * c + μ - μ') / σ' := ⟨_, rfl⟩
  rw [← hw', ← hc'] at h1 ⊢
  have hzero : ∀ z ∈ S, ⟪v - w', z⟫ + (d - c') = 0 := by
    intro z hz
    have h := hagree z hz
    rw [← h1 z] at h
    simp only [scaledLayer] at h
    have h' : σ' * ((⟪v, z⟫ + d) - (⟪w', z⟫ + c')) = 0 := by linarith
    rw [inner_sub_left]
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' hσ'
    · linarith
  let f : E →ᵃ[ℝ] ℝ := (innerₛₗ ℝ (v - w')).toAffineMap + AffineMap.const ℝ E (d - c')
  have hf : ∀ z, f z = ⟪v - w', z⟫ + (d - c') := fun z => rfl
  have hall : ∀ z, f z = 0 := by
    intro z
    have hmem : f z ∈ (affineSpan ℝ S).map f := by
      rw [hS]
      exact AffineSubspace.mem_map.2 ⟨z, AffineSubspace.mem_top _ _ _, rfl⟩
    rw [AffineSubspace.map_span] at hmem
    have hsub : f '' S ⊆ {0} := by
      rintro _ ⟨z, hz, rfl⟩
      simp [hf, hzero z hz]
    have := affineSpan_mono ℝ hsub hmem
    simpa [AffineSubspace.mem_affineSpan_singleton] using this
  have hd : d - c' = 0 := by
    have := hall 0
    rwa [hf, inner_zero_right, zero_add] at this
  have hv : v - w' = 0 := by
    have := hall (v - w')
    rw [hf, hd, add_zero, real_inner_self_eq_norm_sq] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  exact ⟨eq_of_sub_eq_zero hv, by linarith⟩

/-- **For a last layer $f(x) = \sigma'(\langle v, x\rangle + d) + \mu'$ with $\sigma' \ne 0$
trained on the normalized targets $(y_k - \mu')/\sigma'$ of a finite batch, one gradient step of
size $\eta$ on half the sum of the squared errors changes the output at every input $x'$ by
$-\eta\sum_k (f(x_k) - y_k)(\langle x_k, x'\rangle + 1)$.** Let $E$ be a real inner product space,
$K$ a finite set, $x_k \in E$ and $y_k \in \mathbb{R}$ for $k \in K$, $v \in E$, $d$, $\mu'$ and
$\eta$ real numbers and $\sigma' \ne 0$. Let
$L(v, d) = \frac12 \sum_k \bigl(\langle v, x_k\rangle + d - (y_k - \mu')/\sigma'\bigr)^2$, let
$r_k = \langle v, x_k\rangle + d - (y_k - \mu')/\sigma'$ and
$f(x) = \sigma'(\langle v, x\rangle + d) + \mu'$. Then:

1. the derivative of $L$ in its first argument at $(v, d)$ is the linear map
   $u \mapsto \sum_k r_k \langle x_k, u\rangle$, whose gradient is $\sum_k r_k x_k$;
2. the derivative of $L$ in its second argument at $(v, d)$ is $\sum_k r_k$;
3. with $v^+ = v - \eta\sum_k r_k x_k$ and $d^+ = d - \eta\sum_k r_k$, at every $x' \in E$ the
   new output $\sigma'(\langle v^+, x'\rangle + d^+) + \mu'$ equals
   $f(x') - \eta\sum_k (f(x_k) - y_k)(\langle x_k, x'\rangle + 1)$.

The change in item 3 does not depend on $\sigma'$ and $\mu'$ beyond the outputs $f(x_k)$; for
$\sigma' = 1$ and $\mu' = 0$ it is the change of a gradient step of size $\eta$ on
$\frac12 \sum_k (\langle u, x_k\rangle + e - y_k)^2$ for a last layer $\langle u, x\rangle + e$
without normalization.

Source: for one example, item 3, the fact that a gradient step on the normalized targets changes the
outputs as the same step on a last layer without normalization does, is known: H. van Hasselt, A.
Guez, M. Hessel, V. Mnih and D. Silver, *Learning values across many orders of magnitude*, NeurIPS
2016 (not read; unverified). Derived here: items 1 and 2, and item 3 for a batch of several
examples, with their proofs. -/
theorem normalized_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Type*} [Fintype K] {σ' : ℝ} (hσ' : σ' ≠ 0) (μ' η : ℝ) (x : K → E) (y : K → ℝ)
    (v : E) (d : ℝ) :
    HasFDerivAt (fun v' : E => (1 / 2 : ℝ) * ∑ k, (⟪v', x k⟫ + d - (y k - μ') / σ') ^ 2)
      (∑ k, (⟪v, x k⟫ + d - (y k - μ') / σ') • innerSL ℝ (x k)) v ∧
    HasDerivAt (fun d' : ℝ => (1 / 2 : ℝ) * ∑ k, (⟪v, x k⟫ + d' - (y k - μ') / σ') ^ 2)
      (∑ k, (⟪v, x k⟫ + d - (y k - μ') / σ')) d ∧
    ∀ x' : E,
      scaledLayer σ' μ' (v - η • ∑ k, (⟪v, x k⟫ + d - (y k - μ') / σ') • x k)
          (d - η * ∑ k, (⟪v, x k⟫ + d - (y k - μ') / σ')) x' =
        scaledLayer σ' μ' v d x' -
          η * ∑ k, (scaledLayer σ' μ' v d (x k) - y k) * (⟪x k, x'⟫ + 1) := by
  refine ⟨?_, ?_, fun x' => ?_⟩
  · have hk : ∀ k ∈ (Finset.univ : Finset K),
        HasFDerivAt (fun v' : E => (⟪v', x k⟫ + d - (y k - μ') / σ') ^ 2)
          ((2 * (⟪v, x k⟫ + d - (y k - μ') / σ')) • innerSL ℝ (x k)) v := by
      intro k _
      have h0 : HasFDerivAt (fun v' : E => ⟪v', x k⟫) (innerSL ℝ (x k)) v := by
        refine (innerSL ℝ (x k)).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v' => ?_)
        simp [real_inner_comm]
      refine (((h0.add_const (d - (y k - μ') / σ')).pow 2).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v' => by ring)
      congr 1
      push_cast
      ring
    have hs := (HasFDerivAt.fun_sum hk).const_mul (1 / 2 : ℝ)
    convert hs using 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    congr 1
    ring
  · have hk : ∀ k ∈ (Finset.univ : Finset K),
        HasDerivAt (fun d' : ℝ => (⟪v, x k⟫ + d' - (y k - μ') / σ') ^ 2)
          (2 * (⟪v, x k⟫ + d - (y k - μ') / σ')) d := by
      intro k _
      refine ((((hasDerivAt_id' d).add_const (⟪v, x k⟫ - (y k - μ') / σ')).fun_pow 2).congr_deriv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun d' => by ring)
      push_cast
      ring
    have hs := (HasDerivAt.fun_sum hk).const_mul (1 / 2 : ℝ)
    convert hs using 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  · obtain ⟨r, hr⟩ : ∃ r : K → ℝ, ∀ k, r k = ⟪v, x k⟫ + d - (y k - μ') / σ' :=
      ⟨_, fun _ => rfl⟩
    have hres : ∀ k, σ' * r k = scaledLayer σ' μ' v d (x k) - y k := by
      intro k
      rw [hr k]
      simp only [scaledLayer]
      field_simp
      ring
    have e1 : ∑ k, (scaledLayer σ' μ' v d (x k) - y k) * (⟪x k, x'⟫ + 1) =
        σ' * (∑ k, r k * ⟪x k, x'⟫ + ∑ k, r k) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hres k]
      ring
    simp only [← hr]
    rw [e1]
    simp only [scaledLayer, inner_sub_left, sum_inner, real_inner_smul_left]
    ring

/-- **For a last layer $f(z) = \sigma'(\langle v, z\rangle + d) + \mu'$ with $\sigma' \ne 0$, the
derivative in the features $z$ of the normalized squared error
$\frac12(\langle v, z\rangle + d - (y - \mu')/\sigma')^2$ is $1/\sigma'^2$ times that of the
squared error $\frac12(f(z) - y)^2$.** Let $E$ be a real inner product space, $v, x \in E$, $d$,
$y$ and $\mu'$ real numbers and $\sigma' \ne 0$, and let
$f(z) = \sigma'(\langle v, z\rangle + d) + \mu'$. Then:

1. $f(z) = \langle \sigma' v, z\rangle + \sigma' d + \mu'$ for every $z \in E$;
2. the derivative of $z \mapsto \frac12(f(z) - y)^2$ at $x$ is the linear map
   $u \mapsto (f(x) - y)\langle \sigma' v, u\rangle$;
3. the derivative of $z \mapsto \frac12(\langle v, z\rangle + d - (y - \mu')/\sigma')^2$ at $x$ is
   the linear map $u \mapsto \sigma'^{-2}(f(x) - y)\langle \sigma' v, u\rangle$.

Source: the factor $1/\sigma'^2$ between the two derivatives in the features, items 2 and 3 read
together, is known: H. van Hasselt, A. Guez, M. Hessel, V. Mnih and D. Silver, *Learning values
across many orders of magnitude*, NeurIPS 2016 (not read; unverified). Derived here: item 1, and
items 2 and 3 for features in any real inner product space, with their proofs. -/
theorem feature_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ' : ℝ} (hσ' : σ' ≠ 0) (μ' : ℝ) (v : E) (d y : ℝ) (x : E) :
    (∀ z, scaledLayer 1 0 (σ' • v) (σ' * d + μ') z = scaledLayer σ' μ' v d z) ∧
    HasFDerivAt (fun z : E => (1 / 2 : ℝ) * (scaledLayer 1 0 (σ' • v) (σ' * d + μ') z - y) ^ 2)
      ((scaledLayer σ' μ' v d x - y) • innerSL ℝ (σ' • v)) x ∧
    HasFDerivAt (fun z : E => (1 / 2 : ℝ) * (⟪v, z⟫ + d - (y - μ') / σ') ^ 2)
      ((1 / σ' ^ 2) • ((scaledLayer σ' μ' v d x - y) • innerSL ℝ (σ' • v))) x := by
  have h1 : ∀ z, scaledLayer 1 0 (σ' • v) (σ' * d + μ') z = scaledLayer σ' μ' v d z := by
    intro z
    simp only [scaledLayer, real_inner_smul_left]
    ring
  refine ⟨h1, ?_, ?_⟩
  · have h0 : HasFDerivAt (fun z : E => scaledLayer 1 0 (σ' • v) (σ' * d + μ') z - y)
        (innerSL ℝ (σ' • v)) x := by
      have := ((innerSL ℝ (σ' • v)).hasFDerivAt (x := x)).add_const (σ' * d + μ' - y)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp only [scaledLayer, innerSL_apply_apply]
      ring
    have h3 := (h0.pow 2).const_mul (1 / 2 : ℝ)
    refine h3.congr_fderiv ?_
    rw [h1 x]
    ext u
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  · have h0 : HasFDerivAt (fun z : E => ⟪v, z⟫) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
    refine ((((h0.add_const (d - (y - μ') / σ')).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
      ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by ring)
    ext u
    simp only [smul_apply, scaledLayer, smul_eq_mul]
    norm_num
    field_simp
    ring

end Cslib.MachineLearning.RunningTargetScale
