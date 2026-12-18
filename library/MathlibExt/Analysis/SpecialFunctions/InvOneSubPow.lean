/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The function `u ↦ (1 - u)⁻ⁿ`

For a natural number `n`, the function `u ↦ ((1 - u) ^ n)⁻¹` on `u < 1`:

* lies above its tangent line at `0`, `1 + n u ≤ (1 - u)⁻ⁿ`;
* differs from it by `O(u²)` as `u → 0`;
* is monotone and convex on `u < 1`, and strictly increasing for `n ≠ 0`;
* tends to `+∞` as `u → 1` from below, for `n ≠ 0`.

## Main results

* `one_add_mul_le_inv_one_sub_pow`: `1 + n u ≤ (1 - u)⁻ⁿ` for `u < 1`.
* `isBigO_inv_one_sub_pow_sub_one_sub_mul`: `(1 - u)⁻ⁿ - 1 - n u = O(u²)` as `u → 0`.
* `monotoneOn_inv_one_sub_pow`, `strictMonoOn_inv_one_sub_pow`, `convexOn_inv_one_sub_pow`:
  monotonicity and convexity on `u < 1`.
* `tendsto_inv_one_sub_pow_nhdsLT_one`: the limit `+∞` as `u → 1⁻` for `n ≠ 0`.

## Implementation notes

The lower bound is Bernoulli's inequality `one_add_mul_le_pow` for `(1 - u)⁻¹ = 1 + v` with
`v = u / (1 - u) ≥ u`. The second-order bound uses Bernoulli's inequality `(1 - u)ⁿ ≥ 1 - n u`,
which gives `(1 - u)ⁿ (1 + n u) ≥ 1 - n² u²` when `1 + n u ≥ 0`. Convexity is `convexOn_zpow`
composed with `u ↦ 1 - u`.
-/

@[expose] public section

open Filter Topology Set Asymptotics

/-- **Bernoulli's inequality for `(1 - u)⁻ⁿ`.** For a natural number $n$ and a real number
$u < 1$, $1 + n u \le (1 - u)^{-n}$.

Source: derived here: with $v = u / (1 - u)$, $(1 - u)^{-1} = 1 + v$ and $v \ge u$, and Bernoulli's
inequality gives $(1 + v)^n \ge 1 + n v$. -/
theorem one_add_mul_le_inv_one_sub_pow (n : ℕ) {u : ℝ} (hu : u < 1) :
    1 + n * u ≤ ((1 - u) ^ n)⁻¹ := by
  have h1 : 0 < 1 - u := by linarith
  have hvu : u ≤ u / (1 - u) := by
    rw [le_div_iff₀ h1]
    nlinarith [sq_nonneg u]
  have hv : (1 - u)⁻¹ = 1 + u / (1 - u) := by
    field_simp
    ring
  have hv2 : -2 ≤ u / (1 - u) := by
    have : 0 < 1 + u / (1 - u) := by rw [← hv]; positivity
    linarith
  calc 1 + n * u ≤ 1 + n * (u / (1 - u)) := by gcongr
    _ ≤ (1 + u / (1 - u)) ^ n := one_add_mul_le_pow hv2 n
    _ = ((1 - u) ^ n)⁻¹ := by rw [← hv, inv_pow]

/-- **Second-order error of the tangent line of `(1 - u)⁻ⁿ`.** For a natural number $n$,
$(1 - u)^{-n} - 1 - n u = O(u^2)$ as $u \to 0$.

Source: derived here: for $u \le 1/2$ with $1 + n u \ge 0$, Bernoulli's inequality
$(1 - u)^n \ge 1 - n u$ gives
$0 \le (1 - u)^{-n} - 1 - n u = \big(1 - (1 - u)^n (1 + n u)\big) / (1 - u)^n \le 2^n n^2 u^2$. -/
theorem isBigO_inv_one_sub_pow_sub_one_sub_mul (n : ℕ) :
    (fun u : ℝ => ((1 - u) ^ n)⁻¹ - 1 - n * u) =O[𝓝 0] fun u => u ^ 2 := by
  refine IsBigO.of_bound (2 ^ n * n ^ 2) ?_
  have hn1 : (0 : ℝ) < 1 / (n + 1) := by positivity
  filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hn1) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  obtain ⟨hl, hr⟩ := hu
  have h1 : 0 < 1 - u := by linarith
  have hnu : 0 ≤ 1 + n * u := by
    have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)
    have hfrac : (n : ℝ) * (1 / (n + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    nlinarith
  have hb : 1 - n * u ≤ (1 - u) ^ n := by
    have h := one_add_mul_le_pow (a := -u) (by linarith) n
    simpa [sub_eq_add_neg] using h
  have hlow := one_add_mul_le_inv_one_sub_pow n (by linarith : u < 1)
  have hpos : 0 < (1 - u) ^ n := pow_pos h1 n
  have hnum : 1 - (1 - u) ^ n * (1 + n * u) ≤ n ^ 2 * u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb hnu]
  have h2 : 1 ≤ 2 ^ n * (1 - u) ^ n := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have heq : ((1 - u) ^ n)⁻¹ - 1 - n * u = (1 - (1 - u) ^ n * (1 + n * u)) / (1 - u) ^ n := by
    field_simp
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg u),
    heq, div_le_iff₀ hpos]
  calc 1 - (1 - u) ^ n * (1 + n * u) ≤ n ^ 2 * u ^ 2 := hnum
    _ ≤ n ^ 2 * u ^ 2 * (2 ^ n * (1 - u) ^ n) :=
        le_mul_of_one_le_right (by positivity) h2
    _ = 2 ^ n * n ^ 2 * u ^ 2 * (1 - u) ^ n := by ring

/-- **Strict monotonicity of `(1 - u)⁻ⁿ`.** For a natural number $n \ne 0$, the function
$u \mapsto (1 - u)^{-n}$ is strictly increasing on $u < 1$.

Source: derived here: $u \mapsto 1 - u$ is decreasing and positive on $u < 1$, and $x \mapsto x^n$
is increasing and $x \mapsto x^{-1}$ decreasing on $x > 0$. -/
theorem strictMonoOn_inv_one_sub_pow {n : ℕ} (hn : n ≠ 0) :
    StrictMonoOn (fun u : ℝ => ((1 - u) ^ n)⁻¹) (Iio 1) := by
  intro a ha b hb hab
  have h1 : 0 < 1 - b := sub_pos.2 hb
  exact (inv_lt_inv₀ (pow_pos (sub_pos.2 ha) n) (pow_pos h1 n)).2
    (pow_lt_pow_left₀ (by linarith) h1.le hn)

/-- **Monotonicity of `(1 - u)⁻ⁿ`.** For a natural number $n$, the function
$u \mapsto (1 - u)^{-n}$ is monotone on $u < 1$.

Source: derived here: it is constant for $n = 0$ and strictly increasing otherwise. -/
theorem monotoneOn_inv_one_sub_pow (n : ℕ) :
    MonotoneOn (fun u : ℝ => ((1 - u) ^ n)⁻¹) (Iio 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro a _ b _ _
    simp
  · exact (strictMonoOn_inv_one_sub_pow hn).monotoneOn

/-- **Convexity of `(1 - u)⁻ⁿ`.** For a natural number $n$, the function $u \mapsto (1 - u)^{-n}$ is
convex on $u < 1$.

Source: derived here: $x \mapsto x^{-n}$ is convex on $x > 0$, and $u \mapsto 1 - u$ is affine. -/
theorem convexOn_inv_one_sub_pow (n : ℕ) :
    ConvexOn ℝ (Iio 1) fun u : ℝ => ((1 - u) ^ n)⁻¹ := by
  refine ⟨convex_Iio 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := (convexOn_zpow (𝕜 := ℝ) (-(n : ℤ))).2 (mem_Ioi.2 (sub_pos.2 hx))
    (mem_Ioi.2 (sub_pos.2 hy)) ha hb hab
  have he : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]
    linear_combination hab
  simp only [zpow_neg, zpow_natCast, he] at hz
  exact hz

/-- **Limit of `(1 - u)⁻ⁿ` at `1`.** For a natural number $n \ne 0$, $(1 - u)^{-n} \to +\infty$ as
$u \to 1$ from below.

Source: derived here: $(1 - u)^n \to 0$ through positive values. -/
theorem tendsto_inv_one_sub_pow_nhdsLT_one {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun u : ℝ => ((1 - u) ^ n)⁻¹) (𝓝[<] 1) atTop := by
  refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (f := fun u : ℝ => (1 - u) ^ n) ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun u : ℝ => (1 - u) ^ n) (𝓝 1) (𝓝 ((1 - 1) ^ n)) :=
      ((continuous_const.sub continuous_id).pow n).tendsto 1
    rw [sub_self, zero_pow hn] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos (sub_pos.2 hu) n
