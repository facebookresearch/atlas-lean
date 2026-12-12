/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Uniform convergence sets for power series with decreasing coefficients

On the closed unit disk, multiplication of a tail by $1-z$ gives an estimate in terms of its
first coefficient. The point $1$ is special because there the ordinary partial sums reduce to
those of the real coefficient series. We use natural-order partial sums even on the boundary.
-/

public section

open Filter Set Finset Metric
open scoped Topology

namespace MathlibExt.PowerSeries

/-- **Multiplying a power-series tail by $1-z$ bounds it by twice its first coefficient.**
Let $(a_k)$ be a nonnegative, nonincreasing sequence of real numbers, let $z$ belong to the
closed complex unit disk, and let $m\le n$ be natural numbers. Then $|1-z|$ times the distance
between the partial sums of $\sum_k a_k z^k$ with $n$ and $m$ terms is at most $2a_m$.

Source: proved here. For the Cauchy tail condition see Jiří Lebl, *Basic Analysis II*, v6.3,
§11.1, Proposition 11.1.4 and Exercise 11.1.4, p. 142, https://www.jirka.org/ra/.
The quantitative estimate for power-series tails is a separate result. -/
theorem norm_one_sub_mul_tail_le {a : ℕ → ℝ} (ha : Antitone a) (hn : ∀ k, 0 ≤ a k)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖1 - z‖ * ‖(∑ k ∈ range n, (a k : ℂ) * z ^ k) - (∑ k ∈ range m, (a k : ℂ) * z ^ k)‖ ≤
      2 * a m := by
  let b (k : ℕ) := (a k : ℂ) * z ^ k
  let P (k : ℕ) := ∑ i ∈ range k, b i
  let R (k : ℕ) := (1 - z) * (P k - P m) + b k - b m
  have hpow (k : ℕ) : ‖z ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hb (k : ℕ) : ‖b k‖ ≤ a k := by
    dsimp [b]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn k)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hpow k) (hn k)
  have hR (k : ℕ) (hk : m ≤ k) : ‖R k‖ ≤ a m - a k := by
    induction k, hk using Nat.le_induction with
    | base => simp [R]
    | succ k _ ih =>
      have step : R (k + 1) = R k + ((a (k + 1) - a k : ℝ) : ℂ) * z ^ (k + 1) := by
        simp only [R, P, sum_range_succ, b, Complex.ofReal_sub, pow_succ]; ring
      have hdiff : 0 ≤ a k - a (k + 1) := sub_nonneg.mpr (ha (Nat.le_succ _))
      have term : ‖((a (k + 1) - a k : ℝ) : ℂ) * z ^ (k + 1)‖ ≤ a k - a (k + 1) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hdiff]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hpow (k + 1)) hdiff
      rw [step]; exact (norm_add_le _ _).trans ((add_le_add ih term).trans_eq (by ring))
  change ‖1 - z‖ * ‖P n - P m‖ ≤ _
  rw [← norm_mul, show (1 - z) * (P n - P m) = R n + b m - b n by dsimp [R]; ring]
  linarith only [norm_sub_le (R n + b m) (b n), norm_add_le (R n) (b m), hR n hmn, hb m, hb n]

/-- **Uniform convergence on a subset of the unit disk is decided by the coefficients and $1$.**
Let the real coefficients $a_k$ decrease monotonically to zero, and let $S$ be any subset of
the closed complex unit disk. The ordinary partial sums of $\sum_k a_k z^k$ converge uniformly
on $S$ exactly when $\sum_k a_k$ is summable or the closure of $S$ does not contain $1$.

Source: proved here. The uniform Cauchy criterion is posed as an exercise in Jiří Lebl,
*Basic Analysis II*, v6.3, §11.2, Exercise 11.2.2, p. 151 (Proposition 11.2.3, p. 145),
https://www.jirka.org/ra/. The classification of sets for these power series is derived here. -/
theorem exists_uniform_limit_iff_summable_or_one_notMem_closure {a : ℕ → ℝ} (ha : Antitone a)
    (h0 : Tendsto a atTop (𝓝 0)) {S : Set ℂ} (hS : ∀ z ∈ S, ‖z‖ ≤ 1) :
    (∃ F : ℂ → ℂ, TendstoUniformlyOn
      (fun n z ↦ ∑ k ∈ range n, (a k : ℂ) * z ^ k) F atTop S) ↔
      Summable a ∨ (1 : ℂ) ∉ closure S := by
  classical
  let P (n : ℕ) (z : ℂ) := ∑ k ∈ range n, (a k : ℂ) * z ^ k
  have hn : ∀ k, 0 ≤ a k := ha.le_of_tendsto h0
  constructor
  · rintro ⟨F, hF⟩
    by_cases h1 : (1 : ℂ) ∈ closure S
    · left
      have hone (n) : P n 1 = ((∑ k ∈ range n, a k : ℝ) : ℂ) := by simp [P, Complex.ofReal_sum]
      have cont (n) : Continuous (P n) := by dsimp [P]; fun_prop
      have hC : CauchySeq (fun n ↦ ∑ k ∈ range n, a k) := by
        refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ :=
          Metric.uniformCauchySeqOn_iff.mp hF.uniformCauchySeqOn (ε / 2) (half_pos hε)
        refine ⟨N, fun i hi j hj ↦ ?_⟩
        have hc : IsClosed {z | dist (P i z) (P j z) ≤ ε / 2} :=
          isClosed_le ((cont i).dist (cont j)) continuous_const
        have H : dist (P i 1) (P j 1) ≤ ε / 2 :=
          closure_minimal (fun z hz ↦ (hN i hi j hj z hz).le) hc h1
        simpa only [hone, Complex.isometry_ofReal.dist_eq] using H.trans_lt (half_lt_self hε)
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
      exact ⟨L, (hasSum_iff_tendsto_nat_of_nonneg hn L).mpr hL⟩
    · exact Or.inr h1
  · rintro (hs | hs)
    · refine ⟨_, tendstoUniformlyOn_tsum_nat hs fun k z hz ↦ ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn k), norm_pow]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) (norm_nonneg _) (hS z hz)) (hn k)
    · have hout : (closure S)ᶜ ∈ 𝓝 (1 : ℂ) :=
        (isClosed_closure : IsClosed (closure S)).isOpen_compl.mem_nhds hs
      obtain ⟨r, hr, sep⟩ := Metric.mem_nhds_iff.mp hout
      have away (z) (hz : z ∈ S) : r ≤ ‖1 - z‖ := by
        by_contra! h
        have H : z ∈ ball (1 : ℂ) r := by simpa [mem_ball, dist_comm z, dist_eq_norm] using h
        exact (sep H) (subset_closure hz)
      have hC : UniformCauchySeqOn P atTop S := by
        refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h0).2 (ε * r / 2) (by positivity))
        have tail {i j} (hi : N ≤ i) (hij : i ≤ j) {z} (hz : z ∈ S) : dist (P j z) (P i z) < ε := by
          rw [dist_eq_norm]
          have H : ‖1 - z‖ * ‖P j z - P i z‖ ≤ 2 * a i :=
            norm_one_sub_mul_tail_le ha hn (hS z hz) hij
          by_contra! h
          have K := mul_le_mul (away z hz) h hε.le (norm_nonneg _)
          nlinarith only [K, H, hN i hi]
        refine ⟨N, fun i hi j hj z hz ↦ ?_⟩
        rcases le_total i j with hij | hji
        · rw [dist_comm]; exact tail hi hij hz
        · exact tail hj hji hz
      have ex (z : ℂ) (hz : z ∈ S) : ∃ l : ℂ, Tendsto (fun n ↦ P n z) atTop (𝓝 l) :=
        cauchySeq_tendsto_of_complete (hC.cauchySeq hz)
      let F (z : ℂ) := if hz : z ∈ S then (ex z hz).choose else 0
      refine ⟨F, hC.tendstoUniformlyOn_of_tendsto (fun z hz ↦ ?_)⟩
      simpa only [F, dite_eq_left hz] using (ex z hz).choose_spec

end MathlibExt.PowerSeries
