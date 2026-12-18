/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Series.RiemannRearrangement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sampling the partial sums of a series

Sampling every fixed number of terms detects ordinary convergence if the terms vanish. Neither
vanishing terms nor convergence on an arbitrary subsequence by itself fills the gaps between
sampled partial sums.
-/

public section

open Filter Topology Finset Real
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

namespace Real

/-- **Every fixed block length detects the sum of a series with vanishing terms.**
Suppose $x_n\to0$, and for a positive integer $m$ the partial sums of the first $mk$ terms
tend to $L$ as $k\to\infty$. Then the series of the $x_n$ converges in its given order to $L$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.5, Exercise 2.5.13(a), p. 98; terms are
indexed from zero here. Identifying the full sum with the given subsequential limit is derived
here. -/
theorem orderedHasSum_of_fixed_block_limit {x : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {L : ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (hb : Tendsto (fun k => ∑ i ∈ range (m * k), x i) atTop (𝓝 L)) : OrderedHasSum x L := by
  let S (n : ℕ) := ∑ i ∈ range n, x i
  have hmul : Tendsto (fun k : ℕ => m * k) atTop atTop :=
    (show StrictMono (m * ·) from fun _ _ h => Nat.mul_lt_mul_of_pos_left h hm).tendsto_atTop
  have hres (r : ℕ) : Tendsto (fun k => S (m * k + r)) atTop (𝓝 L) := by
    induction r with
    | zero => simpa only [Nat.add_zero] using hb
    | succ r ih =>
      have ht := hx.comp ((tendsto_add_atTop_nat r).comp hmul)
      simpa only [S, Nat.add_succ, sum_range_succ, Function.comp_def, add_zero] using ih.add ht
  have hdiv : Tendsto (fun n : ℕ => n/m) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k*m)] with n hn using (Nat.le_div_iff_mul_le hm).mpr hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hall : ∀ᶠ k in atTop, ∀ r : Fin m, dist (S (m * k+r)) L < ε :=
    eventually_all.mpr fun r => Metric.tendsto_nhds.mp (hres r) ε hε
  filter_upwards [hdiv.eventually hall] with n hn
  simpa only [Nat.div_add_mod] using hn ⟨n % m, Nat.mod_lt n hm⟩

private theorem diffs_telescope (S : ℕ → ℝ) (h : S 0 = 0) (n : ℕ) :
    ∑ i ∈ range n, (S (i+1) - S i) = S n := by rw [sum_range_sub, h, sub_zero]

/-- **Even partial sums can converge while the terms fail to tend to zero.**
There is a real series for which the even partial sums converge to zero but the terms do not
tend to zero, and the full sequence of partial sums has no finite limit.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.5, Exercise 2.5.13(b), p. 98. The exercise
requires existence of an even-subsequence limit, not its value; the value zero is derived here for
this example. -/
theorem exists_even_partial_limit_not_null_terms :
    ∃ x : ℕ → ℝ, Tendsto (fun k => ∑ i ∈ range (2*k), x i) atTop (𝓝 0) ∧
      (¬ Tendsto x atTop (𝓝 0)) ∧ ¬ ∃ L, OrderedHasSum x L := by
  let S (n : ℕ) : ℝ := (n % 2 : ℕ)
  let x (n : ℕ) := S (n+1) - S n
  have hS := diffs_telescope S (by simp [S])
  have he (k : ℕ) : S (2*k) = 0 := by simp [S]
  have hx (k : ℕ) : x (2*k) = 1 := by simp [x, S, Nat.add_mod]
  have hnot : ¬ Tendsto x atTop (𝓝 0) := by
    intro h
    have hm : StrictMono (fun k : ℕ => 2*k) := fun _ _ h => by dsimp; omega
    have hzero := h.comp hm.tendsto_atTop
    have hone : Tendsto (x ∘ (fun k : ℕ => 2*k)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k => (hx k).symm
    exact one_ne_zero (tendsto_nhds_unique hone hzero)
  exact ⟨x, tendsto_const_nhds.congr (fun k => ((hS (2*k)).trans (he k)).symm), hnot,
    fun ⟨L, hL⟩ => hnot (orderedHasSum_tendsto_zero x L hL)⟩

private noncomputable def wave (n : ℕ) : ℝ := sin (√(n : ℝ) * (π / 2))

private theorem wave_small_steps : Tendsto (fun n => wave (n+1) - wave n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => √(n : ℝ) + √((n : ℝ) + 1)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_add_nonneg (fun _ => sqrt_nonneg _)
  have hr : Tendsto (fun n : ℕ => √((n : ℝ)+1) - √(n : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp hs).congr
    intro n
    change (√(n : ℝ) + √((n : ℝ) + 1))⁻¹ = _
    rw [← one_div]
    symm
    apply (eq_div_iff (by positivity : √(n : ℝ) + √((n : ℝ) + 1) ≠ 0)).mpr
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n), sq_sqrt (by positivity : 0 ≤ (n : ℝ)+1)]
  apply squeeze_zero_norm (a := fun n : ℕ => |(√((n : ℝ)+1) - √(n : ℝ)) * (π/2)|)
  · intro n
    rw [Real.norm_eq_abs, sub_mul]
    simpa only [wave, Nat.cast_add, Nat.cast_one] using
      abs_sin_sub_sin_le (√((n : ℝ)+1) * (π/2)) (√(n : ℝ) * (π/2))
  · simpa only [zero_mul, abs_zero] using (hr.mul_const (π/2)).abs

private theorem wave_sq (n : ℕ) : wave (n^2) = sin (n * (π / 2)) := by
  simp [wave, sqrt_sq (Nat.cast_nonneg (α := ℝ) n)]

/-- **Vanishing terms and a convergent subsequence of partial sums do not imply convergence.**
There exists a real series whose terms tend to zero and whose partial sums along a strictly
increasing subsequence tend to zero, but whose full sequence of partial sums has no finite limit.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.5, Exercise 2.5.13(c), p. 98. The exercise
does not specify the subsequential limit; the zero limit in this example is derived here. -/
theorem exists_null_terms_subsequence_partial_limit_not_convergent :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => ∑ i ∈ range (φ k), x i) atTop (𝓝 0)) ∧
      ¬ ∃ L, OrderedHasSum x L := by
  let x (n : ℕ) := wave (n+1) - wave n
  have hS (n : ℕ) : ∑ i ∈ range n, x i = wave n := diffs_telescope wave (by simp [wave]) n
  have he (k : ℕ) : wave ((4 * k) ^ 2) = 0 := by
    rw [wave_sq, show ((4 * k : ℕ) : ℝ) * (π / 2) = 0 + k * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi, sin_zero]
  have ho (k : ℕ) : wave ((4 * k + 1) ^ 2) = 1 := by
    rw [wave_sq, show ((4 * k + 1 : ℕ) : ℝ) * (π / 2) = π / 2 + k * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi, sin_pi_div_two]
  have hm (a : ℕ) : StrictMono (fun k : ℕ => (4 * k + a) ^ 2) :=
    fun _ _ hij => Nat.pow_lt_pow_left (by omega) (by decide)
  have h0 : Tendsto (fun k => ∑ i ∈ range ((4*k)^2), x i) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k => ((hS _).trans (he k)).symm
  refine ⟨x, wave_small_steps, ⟨_, by simpa using hm 0, h0⟩, ?_⟩
  rintro ⟨L, hL⟩
  have hz : L = 0 := tendsto_nhds_unique (hL.comp (by simpa using (hm 0).tendsto_atTop)) h0
  have h1 : Tendsto (fun k => ∑ i ∈ range ((4*k+1)^2), x i) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k => ((hS _).trans (ho k)).symm
  have ho' : L = 1 := tendsto_nhds_unique (hL.comp (hm 1).tendsto_atTop) h1
  linarith

end Real
