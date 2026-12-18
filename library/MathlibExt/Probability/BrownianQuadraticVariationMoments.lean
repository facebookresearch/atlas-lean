/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BrownianQuadraticVariation
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import MathlibExt.Probability.ContinuousDistributions

/-!
# Exact moments of the quadratic variation of Brownian motion along a uniform mesh

Let `B` be a pre-Brownian motion (Mathlib's `IsPreBrownianReal`; every Brownian motion is one),
`T ≥ 0` a horizon and `n ≥ 1`. Along the uniform mesh `t_k = T k / n` of `[0, T]`, the increments
`B t_{k+1} - B t_k` are independent with law `N(0, T / n)`
(`IsPreBrownianReal.iIndepFun_increment_uniformMesh`,
`IsPreBrownianReal.hasLaw_increment_uniformMesh`), so their squares have mean `T / n` and
variance `2 (T / n)²` (`IsPreBrownianReal.integral_sq_increment_uniformMesh`,
`IsPreBrownianReal.variance_sq_increment_uniformMesh`), and the quadratic sum
`Q_n = ∑_{k < n} (B t_{k+1} - B t_k)²` has

* mean `E Q_n = T` (`IsPreBrownianReal.integral_sum_sq_increment_uniformMesh`);
* variance `Var Q_n = E (Q_n - T)² = 2 T² / n`
  (`IsPreBrownianReal.variance_sum_sq_increment_uniformMesh`,
  `IsPreBrownianReal.integral_sum_sq_increment_uniformMesh_sub_sq`);
* `L²` distance `‖Q_n - T‖₂ = √(2 / n) T` to `T`
  (`IsPreBrownianReal.eLpNorm_sum_sq_increment_uniformMesh_sub`), an explicit rate for the limit
  `Q_n → T` of `IsPreBrownianReal.tendsto_eLpNorm_sum_sq_sub`.

`IsPreBrownianReal.moments_sum_sq_increment_uniformMesh` collects these statements. The Gaussian
moments they use are the second moment `∫ x² dN(0, v) = v`, main's
`MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal` at mean `0`, and
`Var_{N(0, v)}[x²] = 2 v²` (`variance_fun_sq_gaussianReal`), stated for every `v ≥ 0`.

## Implementation notes

Times are in `ℝ≥0`, and the mesh points are `T * k / n`, as in
`IsPreBrownianReal.tendsto_eLpNorm_sum_sq_sub`. The independence of the increments is
`HasIndepIncrements.nat` for the pre-Brownian motion, their laws are
`IsPreBrownianReal.hasLaw_sub`, and the variance of the sum of the independent squared increments
is the sum of their variances (`IndepFun.variance_sum`). With `n = 0` the increments vanish and
`T / 0 = 0`, so the statements about the increments and the variance hold for every `n`. The
private `memLp_sq_gaussianReal` repeats the Hölder-exponent argument of the private
`gaussian_centered_stats` of `MathlibExt.Probability.BrownianQuadraticVariation`.

## References

* G. F. Lawler, *Stochastic Calculus: An Introduction with Applications*, author's draft, last
  revised 15 February 2023, Section 2.8, p. 63.
* D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of
  Kansas, Section 3.1, proof of Proposition 3.2, p. 12 (read in the Wayback Machine's copy of
  9 September 2025 of the author's posting `nualart.ku.edu/Course.pdf`).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-! ### Moments of a centered Gaussian -/

-- The function `x ↦ x²` is square integrable under a centered Gaussian.
private lemma memLp_sq_gaussianReal (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 v) := by
  have h4 : MemLp (fun x : ℝ ↦ x) 4 (gaussianReal 0 v) := memLp_id_gaussianReal 4
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    change (↑(4 : ℝ≥0) : ℝ≥0∞)⁻¹ + (↑(4 : ℝ≥0) : ℝ≥0∞)⁻¹ = (↑(2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
    norm_num⟩
  convert (h4.mul h4 : MemLp _ 2 _) using 1
  ext x
  simp [pow_two]

/-- **The variance of the square of a centered Gaussian.** For every real number $v \ge 0$, the
function $x \mapsto x^2$ has variance $2 v^2$ under the centered Gaussian law $N(0, v)$:

$$\int \Big(x^2 - \int y^2 \, dN(0, v)(y)\Big)^2 dN(0, v)(x) = 2 v^2,$$

where $\int y^2 \, dN(0, v)(y) = v$.

Source: G. F. Lawler, *Stochastic Calculus: An Introduction with Applications*, author's draft, last
revised 15 February 2023, Section 2.8, p. 63, which states $\mathbb E[Z^2] = 1$,
$\mathbb E[Z^4] = 3$ and $\operatorname{Var}[Z^2] = 2$ for a standard normal $Z$, the case $v = 1$;
derived here: the statement for every $v \ge 0$, from the fourth moment
$\int x^4 \, dN(0, v)(x) = 3 v^2$ (`integral_pow_four_gaussianReal`) and the second moment
$\int x^2 \, dN(0, v)(x) = v$
(`MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal`). -/
theorem variance_fun_sq_gaussianReal (v : ℝ≥0) :
    Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 v] = 2 * (v : ℝ) ^ 2 := by
  have hm := memLp_sq_gaussianReal v
  have hm2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = v := by
    simpa using MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 v
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := hm.integrable one_le_two
  have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
    convert hm.integrable_sq using 1
    ext x
    ring
  rw [variance_eq_integral hm.aestronglyMeasurable.aemeasurable, hm2]
  have he : (fun x : ℝ ↦ (x ^ 2 - (v : ℝ)) ^ 2) =
      fun x ↦ x ^ 4 - (2 * (v : ℝ)) * x ^ 2 + (v : ℝ) ^ 2 := by
    ext x
    ring
  have his : Integrable (fun x : ℝ ↦ x ^ 4 - 2 * (v : ℝ) * x ^ 2) (gaussianReal 0 v) := by
    convert hi4.sub (hi2.const_mul (2 * (v : ℝ))) using 1
  rw [he, integral_add his (integrable_const _),
    integral_sub hi4 (hi2.const_mul (2 * (v : ℝ))), integral_const_mul,
    integral_pow_four_gaussianReal, hm2]
  simp
  ring

/-! ### Increments along a uniform mesh -/

-- The `k`-th cell of the uniform mesh of `[0, T]` into `n` cells has length `T / n`.
private lemma nndist_uniformMesh (T : ℝ≥0) (n k : ℕ) :
    nndist (T * (k + 1) / n : ℝ≥0).1 (T * k / n : ℝ≥0).1 = T / n := by
  apply NNReal.coe_injective
  change (nndist ((T * (k + 1) / n : ℝ≥0) : ℝ) ((T * k / n : ℝ≥0) : ℝ) : ℝ) =
    ((T / n : ℝ≥0) : ℝ)
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
    coe_nndist, Real.dist_eq]
  rw [show (T : ℝ) * ((k : ℝ) + 1) / n - (T : ℝ) * k / n = (T : ℝ) / n by ring,
    abs_of_nonneg (by positivity)]

/-- **Law of an increment along a uniform mesh.** Let $B$ be a pre-Brownian motion on a probability
space (a real process indexed by the times $t \ge 0$ whose finite-dimensional laws are those of
Brownian motion, as for every Brownian motion), $T \ge 0$ a real number and $n$, $k$ natural
numbers. Then the increment $B_{T(k + 1)/n} - B_{Tk/n}$ has the centered Gaussian law $N(0, T/n)$,
where $T/0 = 0$.

Source: derived here, from Mathlib's `IsPreBrownianReal.hasLaw_sub` (an increment $B_s - B_t$ has
law $N(0, |s - t|)$). -/
theorem IsPreBrownianReal.hasLaw_increment_uniformMesh (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (n k : ℕ) :
    HasLaw (fun ω ↦ B (T * (k + 1) / n) ω - B (T * k / n) ω) (gaussianReal 0 (T / n)) P := by
  have hl := hB.hasLaw_sub (T * (k + 1) / n) (T * k / n)
  rw [nndist_uniformMesh] at hl
  exact hl

/-- **Independence of the increments along a uniform mesh.** Let $B$ be a pre-Brownian motion on a
probability space (a real process indexed by the times $t \ge 0$ whose finite-dimensional laws are
those of Brownian motion, as for every Brownian motion), $T \ge 0$ a real number and $n$ a natural
number. Then the increments $B_{T(k + 1)/n} - B_{Tk/n}$, for $k \in \mathbb N$, are independent.

Source: derived here, from Mathlib's `IsPreBrownianReal.hasIndepIncrements` and
`HasIndepIncrements.nat`, for the nondecreasing times $k \mapsto Tk/n$. -/
theorem IsPreBrownianReal.iIndepFun_increment_uniformMesh (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (n : ℕ) :
    iIndepFun (fun (k : ℕ) ω ↦ B (T * (k + 1) / n) ω - B (T * k / n) ω) P := by
  have hmono : Monotone (fun k : ℕ ↦ T * k / n) := fun a b hab ↦ by
    simp only
    gcongr
  have h := hB.hasIndepIncrements.nat hmono
  simpa only [Nat.cast_add, Nat.cast_one] using h

-- The squared increments are square integrable.
private lemma memLp_sq_increment_uniformMesh (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n k : ℕ) :
    MemLp (fun ω ↦ (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2) 2 P :=
  (hB.hasLaw_increment_uniformMesh T n k).memLp_comp (memLp_sq_gaussianReal _)

/-- **Second moment of an increment along a uniform mesh.** Let $B$ be a pre-Brownian motion on a
probability space (a real process indexed by the times $t \ge 0$ whose finite-dimensional laws are
those of Brownian motion, as for every Brownian motion), $T \ge 0$ a real number and $n$, $k$
natural numbers. Then

$$\mathbb E\big[\big(B_{T(k + 1)/n} - B_{Tk/n}\big)^2\big] = \frac{T}{n},$$

where $T/0 = 0$.

Source: D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of
Kansas, Section 3.1, p. 12, which states $\mathbb E\big(|B_t - B_s|^2\big) = t - s$ for a Brownian
motion and all $s \le t$, here for $s = Tk/n$ and $t = T(k + 1)/n$.

Source: G. F. Lawler, *Stochastic
Calculus: An Introduction with Applications*, author's draft, last revised 15 February 2023, Section
2.8, p. 63, which states $\mathbb E[Y_j] = 1$ for $Y_j = n\big(B_{j/n} - B_{(j - 1)/n}\big)^2$, the
case $T = 1$; derived here: the statement for pre-Brownian motions. -/
theorem IsPreBrownianReal.integral_sq_increment_uniformMesh (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (n k : ℕ) :
    ∫ ω, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 ∂P = (T : ℝ) / n := by
  have h := (hB.hasLaw_increment_uniformMesh T n k).integral_comp
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [show ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (T / n) = ((T / n : ℝ≥0) : ℝ) by
    simpa using MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0
      (T / n)] at h
  simpa [Function.comp_def] using h

/-- **Variance of a squared increment along a uniform mesh.** Let $B$ be a pre-Brownian motion on a
probability space (a real process indexed by the times $t \ge 0$ whose finite-dimensional laws are
those of Brownian motion, as for every Brownian motion), $T \ge 0$ a real number and $n$, $k$
natural numbers. Then

$$\operatorname{Var}\big[\big(B_{T(k + 1)/n} - B_{Tk/n}\big)^2\big] = 2\Big(\frac{T}{n}\Big)^2,$$

where $T/0 = 0$.

Source: D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of
Kansas, Section 3.1, proof of Proposition 3.2, p. 12, which shows for a Brownian motion and every
subdivision $0 = t_0 < \dots < t_n = t$ of $[0, t]$ that
$\xi_j = (B_{t_{j+1}} - B_{t_j})^2 - (t_{j+1} - t_j)$ is centered with
$\mathbb E[\xi_j^2] = 2(t_{j+1} - t_j)^2$, here for $t_j = jT/n$.

Source: G. F. Lawler, *Stochastic
Calculus: An Introduction with Applications*, author's draft, last revised 15 February 2023, Section
2.8, p. 63, which states $\operatorname{Var}[Y_j] = 2$ for
$Y_j = n\big(B_{j/n} - B_{(j - 1)/n}\big)^2$, the case $T = 1$; derived here: the statement for
pre-Brownian motions and for a degenerate mesh ($T = 0$ or $n = 0$). -/
theorem IsPreBrownianReal.variance_sq_increment_uniformMesh (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (n k : ℕ) :
    Var[fun ω ↦ (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2; P] = 2 * ((T : ℝ) / n) ^ 2 := by
  have hl := hB.hasLaw_increment_uniformMesh T n k
  have h := variance_map (X := fun x : ℝ ↦ x ^ 2) (by fun_prop) hl.aemeasurable
  rw [hl.map_eq, variance_fun_sq_gaussianReal] at h
  rw [show (fun ω ↦ (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2) =
      (fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ B (T * (k + 1) / n) ω - B (T * k / n) ω from rfl, ← h]
  simp

/-! ### Moments of the quadratic sum -/

/-- **Mean of the quadratic variation along a uniform mesh.** Let $B$ be a pre-Brownian motion on a
probability space (a real process indexed by the times $t \ge 0$ whose finite-dimensional laws are
those of Brownian motion, as for every Brownian motion), $T \ge 0$ a real number and $n \ge 1$ a
natural number. Then

$$\mathbb E\Big[\sum_{k < n} \big(B_{T(k + 1)/n} - B_{Tk/n}\big)^2\Big] = T.$$

Source: D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of
Kansas, Section 3.1, proof of Proposition 3.2, p. 12, which shows for a Brownian motion and every
subdivision $0 = t_0 < \dots < t_n = t$ of $[0, t]$ that the variables
$\xi_j = (B_{t_{j+1}} - B_{t_j})^2 - (t_{j+1} - t_j)$ are centered, so that the quadratic sum has
mean $t$, here for $t_j = jT/n$.

Source: G. F. Lawler, *Stochastic Calculus: An Introduction with
Applications*, author's draft, last revised 15 February 2023, Section 2.8, p. 63, which states it
for $T = 1$; derived here: the statement for pre-Brownian motions and for $T = 0$. -/
theorem IsPreBrownianReal.integral_sum_sq_increment_uniformMesh (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 ∂P = T := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [integral_finsetSum _ fun k _ ↦
    (memLp_sq_increment_uniformMesh hB T n k).integrable one_le_two]
  simp_rw [hB.integral_sq_increment_uniformMesh T n]
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- **Variance of the quadratic variation along a uniform mesh.** Let $B$ be a pre-Brownian motion
on a probability space (a real process indexed by the times $t \ge 0$ whose finite-dimensional laws
are those of Brownian motion, as for every Brownian motion), $T \ge 0$ a real number and $n$ a
natural number. Then

$$\operatorname{Var}\Big[\sum_{k < n} \big(B_{T(k + 1)/n} - B_{Tk/n}\big)^2\Big] = \frac{2T^2}{n},$$

where $2T^2/0 = 0$.

Source: D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of
Kansas, Section 3.1, proof of Proposition 3.2, p. 12, which shows for a Brownian motion and every
subdivision $0 = t_0 < \dots < t_n = t$ of $[0, t]$ that the variables
$\xi_j = (B_{t_{j+1}} - B_{t_j})^2 - (t_{j+1} - t_j)$ are independent and centered, with
$\mathbb E\big[\big(\sum_j \xi_j\big)^2\big] = 2\sum_j (t_{j+1} - t_j)^2$, here for $t_j = jT/n$.

Source: G. F. Lawler, *Stochastic Calculus: An Introduction with Applications*, author's draft, last
revised 15 February 2023, Section 2.8, p. 63, which states $\operatorname{Var}[Q_n] = 2/n$ for
$T = 1$; derived here: the statement for pre-Brownian motions and for a degenerate mesh ($T = 0$ or
$n = 0$). -/
theorem IsPreBrownianReal.variance_sum_sq_increment_uniformMesh (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (n : ℕ) :
    Var[fun ω ↦ ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2; P] =
      2 * (T : ℝ) ^ 2 / n := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hfun : (fun ω ↦ ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2) =
      ∑ k ∈ range n, fun ω ↦ (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 := by
    ext ω
    simp [Finset.sum_apply]
  have hind := (hB.iIndepFun_increment_uniformMesh T n).comp (fun _ (x : ℝ) ↦ x ^ 2)
    (fun _ ↦ by fun_prop)
  rw [hfun, IndepFun.variance_sum (fun k _ ↦ memLp_sq_increment_uniformMesh hB T n k)
    (fun i _ j _ hij ↦ hind.indepFun hij)]
  simp_rw [hB.variance_sq_increment_uniformMesh T n]
  rw [sum_const, card_range, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp

/-- **Mean square deviation of the quadratic variation along a uniform mesh.** Let $B$ be a
pre-Brownian motion on a probability space (a real process indexed by the times $t \ge 0$ whose
finite-dimensional laws are those of Brownian motion, as for every Brownian motion), $T \ge 0$ a
real number and $n \ge 1$ a natural number. Then

$$\mathbb E\Big[\Big(\sum_{k < n} \big(B_{T(k + 1)/n} - B_{Tk/n}\big)^2 - T\Big)^2\Big]
= \frac{2T^2}{n}.$$

Source: D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of
Kansas, Section 3.1, proof of Proposition 3.2, p. 12, which computes
$\mathbb E\big[\big(\sum_j (B_{t_{j+1}} - B_{t_j})^2 - t\big)^2\big] = 2\sum_j (t_{j+1} - t_j)^2$
for a Brownian motion and every subdivision $0 = t_0 < \dots < t_n = t$ of $[0, t]$, here for
$t_j = jT/n$.

Source: G. F. Lawler, *Stochastic Calculus: An Introduction with Applications*, author's
draft, last revised 15 February 2023, Section 2.8, p. 63, which states $\mathbb E[Q_n] = 1$ and
$\operatorname{Var}[Q_n] = 2/n$ for $T = 1$; derived here: the statement for pre-Brownian motions
and for $T = 0$. -/
theorem IsPreBrownianReal.integral_sum_sq_increment_uniformMesh_sub_sq
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, (∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 - T) ^ 2 ∂P =
      2 * (T : ℝ) ^ 2 / n := by
  have hm : MemLp (fun ω ↦ ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2) 2 P :=
    memLp_finsetSum _ fun k _ ↦ memLp_sq_increment_uniformMesh hB T n k
  have h := variance_eq_integral (μ := P) hm.aestronglyMeasurable.aemeasurable
  rw [hB.variance_sum_sq_increment_uniformMesh T n,
    hB.integral_sum_sq_increment_uniformMesh T hn] at h
  exact h.symm

/-- **L² distance of the quadratic variation along a uniform mesh to the horizon.** Let $B$ be a
pre-Brownian motion on a probability space (a real process indexed by the times $t \ge 0$ whose
finite-dimensional laws are those of Brownian motion, as for every Brownian motion), $T \ge 0$ a
real number and $n \ge 1$ a natural number. Then

$$\Big\|\sum_{k < n} \big(B_{T(k + 1)/n} - B_{Tk/n}\big)^2 - T\Big\|_{L^2} = \sqrt{2/n}\, T,$$

an explicit rate for the convergence of these quadratic sums to $T$ in $L^2$.

Source: D. Nualart, *Malliavin Calculus and Normal Approximations*, University of Kansas lecture
notes, Section 3.1, proof of Proposition 3.2, p. 12. For Brownian motion on a strictly increasing
partition, the proof computes the expected squared deviation of the quadratic sum from the horizon.

Source: G. F. Lawler, *Stochastic Calculus: An Introduction with Applications*, author's version
of 15 February 2023, Section 2.8, p. 63, for the variance $2/n$ on the unit interval. The norm
formula for pre-Brownian motion, including $T = 0$, is derived here by taking the square root in
`IsPreBrownianReal.integral_sum_sq_increment_uniformMesh_sub_sq`. -/
theorem IsPreBrownianReal.eLpNorm_sum_sq_increment_uniformMesh_sub (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm (fun ω ↦ ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 - T) 2 P =
      ENNReal.ofReal (√(2 / n) * T) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hm : MemLp
      (fun ω ↦ ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 - T) 2 P :=
    (memLp_finsetSum _ fun k _ ↦ memLp_sq_increment_uniformMesh hB T n k).sub (memLp_const _)
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hB.integral_sum_sq_increment_uniformMesh_sub_sq T hn, inv_eq_one_div, ← Real.sqrt_eq_rpow,
    show 2 * (T : ℝ) ^ 2 / n = (√(2 / n) * T) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring,
    Real.sqrt_sq (by positivity)]

/-- **Exact mean and variance of the quadratic variation of Brownian motion along a uniform mesh.**
Let $B$ be a pre-Brownian motion on a probability space (a real process indexed by the times
$t \ge 0$ whose finite-dimensional laws are those of Brownian motion, as for every Brownian motion),
$T \ge 0$ a real number and $n \ge 1$ a natural number, and write $h = T/n$ and
$Q_n = \sum_{k < n} (B_{(k + 1)h} - B_{kh})^2$. Then the increments $B_{(k + 1)h} - B_{kh}$, for
$k \in \mathbb N$, are independent, each with law $N(0, h)$, so that
$\mathbb E[(B_{(k + 1)h} - B_{kh})^2] = h$ and
$\operatorname{Var}[(B_{(k + 1)h} - B_{kh})^2] = 2h^2$, and

$$\mathbb E[Q_n] = T, \qquad \operatorname{Var}[Q_n] = \mathbb E\big[(Q_n - T)^2\big] =
\frac{2T^2}{n}, \qquad \|Q_n - T\|_{L^2} = \sqrt{2/n}\, T.$$

Source: G. F. Lawler, *Stochastic Calculus: An Introduction with Applications*, author's draft, last
revised 15 February 2023, Section 2.8, p. 63, which states for $T = 1$ that the normalized squared
increments are independent, each distributed as $Z^2$ for a standard normal $Z$, and that
$\mathbb E[Q_n] = 1$ and $\operatorname{Var}[Q_n] = 2/n$.

Source: D. Nualart, *Malliavin Calculus and Normal
Approximations*, lecture notes, University of Kansas, Section 3.1, proof of Proposition 3.2, p. 12,
which computes
$\mathbb E\big[\big(\sum_j (B_{t_{j+1}} - B_{t_j})^2 - t\big)^2\big] = 2\sum_j (t_{j+1} - t_j)^2$
for a Brownian motion and every subdivision $0 = t_0 < \dots < t_n = t$ of $[0, t]$; derived here:
the statement for pre-Brownian motions and for $T = 0$, and the $L^2$ distance. -/
theorem IsPreBrownianReal.moments_sum_sq_increment_uniformMesh (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    iIndepFun (fun (k : ℕ) ω ↦ B (T * (k + 1) / n) ω - B (T * k / n) ω) P ∧
      (∀ k : ℕ, HasLaw (fun ω ↦ B (T * (k + 1) / n) ω - B (T * k / n) ω)
        (gaussianReal 0 (T / n)) P) ∧
      (∀ k : ℕ, ∫ ω, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 ∂P = (T : ℝ) / n) ∧
      (∀ k : ℕ, Var[fun ω ↦ (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2; P] =
        2 * ((T : ℝ) / n) ^ 2) ∧
      ∫ ω, ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 ∂P = T ∧
      Var[fun ω ↦ ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2; P] =
        2 * (T : ℝ) ^ 2 / n ∧
      ∫ ω, (∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 - T) ^ 2 ∂P =
        2 * (T : ℝ) ^ 2 / n ∧
      eLpNorm (fun ω ↦ ∑ k ∈ range n, (B (T * (k + 1) / n) ω - B (T * k / n) ω) ^ 2 - T) 2 P =
        ENNReal.ofReal (√(2 / n) * T) :=
  ⟨hB.iIndepFun_increment_uniformMesh T n, hB.hasLaw_increment_uniformMesh T n,
    hB.integral_sq_increment_uniformMesh T n, hB.variance_sq_increment_uniformMesh T n,
    hB.integral_sum_sq_increment_uniformMesh T hn, hB.variance_sum_sq_increment_uniformMesh T n,
    hB.integral_sum_sq_increment_uniformMesh_sub_sq T hn,
    hB.eLpNorm_sum_sq_increment_uniformMesh_sub T hn⟩

end ProbabilityTheory
