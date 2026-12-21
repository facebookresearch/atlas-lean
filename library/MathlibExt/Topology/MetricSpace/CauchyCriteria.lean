/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Criteria for Cauchy sequences and their limits

The bounds involving two indices allow them to vary independently. When the step sizes
contract, no limit or completeness assumption is needed for the Cauchy conclusion.
-/

public section

open Filter Topology

namespace Metric

/-- **Cauchy criterion from contraction of successive increments.** Let $(x_n)_{n\ge0}$
lie in a pseudometric space with distance $d$. If there is a real $r$ with $0<r<1$ such that
$d(x_{n+1},x_{n+2})\le r\,d(x_n,x_{n+1})$ for every $n\ge0$, then $(x_n)$ is Cauchy.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.4, Exercise 2.4.2, p. 86,
https://www.jirka.org/ra/. The exercise treats real sequences; the pseudometric-space
statement is derived here. -/
theorem cauchySeq_of_dist_succ_le_mul_dist {E : Type*} [PseudoMetricSpace E] {x : ℕ → E}
    {r : ℝ} (h₀ : 0 < r) (h₁ : r < 1)
    (h : ∀ n, dist (x (n + 1)) (x (n + 2)) ≤ r * dist (x n) (x (n + 1))) : CauchySeq x := by
  apply cauchySeq_of_le_geometric r (dist (x 0) (x 1)) h₁
  intro n
  simpa only [mul_comm (dist (x 0) (x 1))] using
    le_geom (u := fun k ↦ dist (x k) (x (k + 1))) h₀.le n (fun k _ ↦ h k)

/-- **A Cauchy sequence taking both signs in every tail.** Suppose $(x_n)_{n\ge0}$ is a
Cauchy sequence of real numbers. If for each $N\ge0$ there are indices $i,j\ge N$ with
$x_i<0<x_j$, then $x_n$ tends to zero.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.4, Exercise 2.4.5, p. 86,
https://www.jirka.org/ra/. -/
theorem tendsto_zero_of_cauchySeq_of_both_signs {x : ℕ → ℝ} (hc : CauchySeq x)
    (hs : ∀ N, (∃ i ≥ N, x i < 0) ∧ ∃ j ≥ N, 0 < x j) : Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  obtain ⟨⟨i, hi, hneg⟩, ⟨j, hj, hpos⟩⟩ := hs N
  refine ⟨N, fun k hk ↦ ?_⟩
  have h₁ := (abs_lt.mp (show |x k - x i| < ε from hN k hk i hi)).2
  have h₂ := (abs_lt.mp (show |x k - x j| < ε from hN k hk j hj)).1
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- **A quadratic denominator bound forcing constancy.** Index a real sequence by the
nonnegative integers. Suppose that for all $n,k\ge0$ one has
$|x_n-x_k|\le (n+1)/(k+1)^2$. Then the sequence is Cauchy and each term is equal to $x_0$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.4, Exercise 2.4.6 and its footnote, p. 86,
https://www.jirka.org/ra/. The shifts express the exercise's positive indices. -/
theorem cauchySeq_and_const_of_quadratic_denominator {x : ℕ → ℝ}
    (h : ∀ n k, |x n - x k| ≤ (n + 1 : ℝ) / (k + 1 : ℝ) ^ 2) :
    CauchySeq x ∧ ∀ n, x n = x 0 := by
  have ht (n : ℕ) : Tendsto x atTop (𝓝 (x n)) := by
    have hsucc : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun k : ℕ ↦ (n + 1 : ℝ) / (k + 1 : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hsucc)
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually_lt_const hε)
    refine ⟨N, fun k hk ↦ lt_of_le_of_lt ?_ (hN k hk)⟩
    simpa [Real.dist_eq, abs_sub_comm] using h n k
  exact ⟨(ht 0).cauchySeq, fun n ↦ tendsto_nhds_unique (ht n) (ht 0)⟩

/-- **Independent error bounds for the two indices of a Cauchy sequence.** Let
$(x_n)_{n\ge0}$ take values in a pseudometric space with distance $d$. Assume that the real
sequences $(y_n)$ and $(z_n)$ both tend to zero, and $d(x_m,x_n)\le y_m+z_n$ for all
$m,n\ge0$. Then $(x_n)$ is Cauchy.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.4, Exercise 2.4.9, p. 86,
https://www.jirka.org/ra/. The exercise takes $x_n$ in the real line; the pseudometric-space
statement is derived here. -/
theorem cauchySeq_of_dist_le_add_of_tendsto_zero {E : Type*} [PseudoMetricSpace E]
    {x : ℕ → E} {y z : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0))
    (h : ∀ m n, dist (x m) (x n) ≤ y m + z n) : CauchySeq x := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hy.eventually_lt_const (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz.eventually_lt_const (half_pos hε))
  refine ⟨max M N, fun m hm n hn ↦ (h m n).trans_lt ?_⟩
  have hm' := hM m ((le_max_left M N).trans hm)
  have hn' := hN n ((le_max_right M N).trans hn)
  linarith

end Metric
