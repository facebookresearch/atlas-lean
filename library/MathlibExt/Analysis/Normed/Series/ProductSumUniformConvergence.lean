/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Series.UniformNormConvergence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniform convergence of the sums and products of the moduli of complex functions

For functions `g n : X → ℂ`, `n ≥ 1`, on an arbitrary set, let `Σ_N = ∑_{n=1}^N ‖g n‖` and
`Q_N = ∏_{n=1}^N (1 + ‖g n‖)`. If `Q_N` converges uniformly, so does `Σ_N`; conversely, if `Σ_N`
converges uniformly with a limit bounded above, then `Q_N` converges uniformly.

## Main results

* `tendstoUniformlyOn_sum_norm_and_prod_one_add_norm`: both implications, with Mathlib's
  `TendstoUniformlyOn` on a set `S`.
* `tendsto_supNormOn_sum_norm_and_prod_one_add_norm`: the same statement with uniform convergence
  measured by the supremum errors `supNormOn`, and the boundedness of the limit by a finite
  `supNormOn`.

## Implementation notes

For `n ≤ m` the tails satisfy `Σ_m - Σ_n ≤ Q_m - Q_n`, since `1 + ∑ a j ≤ ∏ (1 + a j)` for
`a j ≥ 0` and `Q_n ≥ 1`, and `Q_m - Q_n ≤ e^K (e^{Σ_m - Σ_n} - 1)` when `Σ_n ≤ K`, by Mathlib's
`Real.prod_one_add_le_exp_sum`. Each bound carries the uniform Cauchy property from one sequence
to the other, and the limits exist by
`UniformApproximation.exists_uniformLimit_iff_tendsto_supNormOn_sub`. The second theorem follows
from the first through `UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub`.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.1)][lebl2026gcca]
-/

open Filter Topology
open scoped ENNReal

public section

/-- For `a j ≥ 0`, `1 + ∑ a j ≤ ∏ (1 + a j)`. -/
private theorem one_add_sum_le_prod_one_add (t : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    1 + ∑ j ∈ t, a j ≤ ∏ j ∈ t, (1 + a j) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 : 1 ≤ ∏ j ∈ t, (1 + a j) := (le_add_of_nonneg_right (Finset.sum_nonneg
      fun j _ => ha j)).trans ih
    nlinarith [ha i]

/-- **Uniform convergence tests for products of complex-valued functions.** Let $S$ be a subset of
a set $X$, let $g_n : X \to \mathbb{C}$ for $n \ge 1$, and let
$\Sigma_N(x) = \sum_{n=1}^N |g_n(x)|$ and $Q_N(x) = \prod_{n=1}^N (1 + |g_n(x)|)$.

1. If $Q_N$ converges uniformly on $S$ to a real-valued function, then $\Sigma_N$ converges
   uniformly on $S$ to a real-valued function.
2. If $\Sigma_N$ converges uniformly on $S$ to a function $L$ that is bounded above on $S$, then
   $Q_N$ converges uniformly on $S$ to a real-valued function.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.1,
Definition 8.1.6 and Proposition 8.1.7, p. 198)][lebl2026gcca]; the proof, posed there as
Exercise 8.1.1, is derived here. -/
theorem tendstoUniformlyOn_sum_norm_and_prod_one_add_norm {X : Type*} {S : Set X}
    {g : ℕ → X → ℂ} :
    ((∃ Q : X → ℝ,
        TendstoUniformlyOn (fun N x => ∏ n ∈ Finset.Icc 1 N, (1 + ‖g n x‖)) Q atTop S) →
      ∃ L : X → ℝ,
        TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.Icc 1 N, ‖g n x‖) L atTop S) ∧
    ∀ L : X → ℝ, TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.Icc 1 N, ‖g n x‖) L atTop S →
      BddAbove (L '' S) →
      ∃ Q : X → ℝ,
        TendstoUniformlyOn (fun N x => ∏ n ∈ Finset.Icc 1 N, (1 + ‖g n x‖)) Q atTop S := by
  have hIcc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
    simpa using Finset.Icc_add_one_left_eq_Ioc 0 N
  have hsum (x : X) {n m : ℕ} (hnm : n ≤ m) : ∑ j ∈ Finset.Icc 1 m, ‖g j x‖ =
      ∑ j ∈ Finset.Icc 1 n, ‖g j x‖ + ∑ j ∈ Finset.Ioc n m, ‖g j x‖ := by
    rw [hIcc, hIcc, Finset.sum_Ioc_consecutive _ (Nat.zero_le n) hnm]
  have hprod (x : X) {n m : ℕ} (hnm : n ≤ m) : ∏ j ∈ Finset.Icc 1 m, (1 + ‖g j x‖) =
      (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) * ∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) := by
    rw [hIcc, hIcc, Finset.prod_Ioc_consecutive _ (Nat.zero_le n) hnm]
  have hnorm (x : X) : ∀ j, 0 ≤ ‖g j x‖ := fun j => norm_nonneg _
  have hQ1 (x : X) (n : ℕ) : 1 ≤ ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖) :=
    Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (norm_nonneg _)
  -- `Σ` and `Q` are monotone in `N`.
  have hSmono (x : X) : Monotone fun N => ∑ j ∈ Finset.Icc 1 N, ‖g j x‖ := fun n m hnm => by
    simp only [hsum x hnm, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun j _ => norm_nonneg _
  have hQmono (x : X) : Monotone fun N => ∏ j ∈ Finset.Icc 1 N, (1 + ‖g j x‖) := fun n m hnm => by
    simp only [hprod x hnm]
    exact le_mul_of_one_le_right (zero_le_one.trans (hQ1 x n))
      (Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨fun ⟨Q, hQ⟩ => ?_, fun L hL ⟨K, hK⟩ => ?_⟩
  · -- `Σ_m - Σ_n ≤ Q_m - Q_n` for `n ≤ m`.
    have key (x : X) {n m : ℕ} (hnm : n ≤ m) :
        ∑ j ∈ Finset.Icc 1 m, ‖g j x‖ - ∑ j ∈ Finset.Icc 1 n, ‖g j x‖ ≤
          ∏ j ∈ Finset.Icc 1 m, (1 + ‖g j x‖) - ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖) := by
      rw [hsum x hnm, hprod x hnm, add_sub_cancel_left]
      have h1 := one_add_sum_le_prod_one_add (Finset.Ioc n m) (hnorm x)
      have hT : 0 ≤ ∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) - 1 := by
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.Ioc n m) => norm_nonneg (g j x)]
      calc ∑ j ∈ Finset.Ioc n m, ‖g j x‖ ≤ ∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) - 1 := by linarith
        _ ≤ (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) * (∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) - 1) :=
          le_mul_of_one_le_left hT (hQ1 x n)
        _ = _ := by ring
    have hcauchy : UniformCauchySeqOn (fun N x => ∑ j ∈ Finset.Icc 1 N, ‖g j x‖) atTop S := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hQ.uniformCauchySeqOn ε hε
      refine ⟨N, fun m hm n hn x hx => lt_of_le_of_lt ?_ (hN m hm n hn x hx)⟩
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · rw [abs_of_nonneg (sub_nonneg.2 (hSmono x hnm)),
          abs_of_nonneg (sub_nonneg.2 (hQmono x hnm))]
        exact key x hnm
      · rw [abs_of_nonpos (sub_nonpos.2 (hSmono x hmn)),
          abs_of_nonpos (sub_nonpos.2 (hQmono x hmn)), neg_sub, neg_sub]
        exact key x hmn
    exact (UniformApproximation.exists_uniformLimit_iff_tendsto_supNormOn_sub
      (F := fun N x => ∑ j ∈ Finset.Icc 1 N, ‖g j x‖) (S := S)).2
      ((UniformApproximation.uniformCauchySeqOn_iff_tendsto_supNormOn_sub
        (F := fun N x => ∑ j ∈ Finset.Icc 1 N, ‖g j x‖) (S := S)).1 hcauchy)
  · -- On `S`, `Σ_n ≤ L ≤ K`, so `Q_n ≤ e^K`, and `Q_m - Q_n ≤ e^K (e^{Σ_m - Σ_n} - 1)`.
    have hSK (x : X) (hx : x ∈ S) (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, ‖g j x‖ ≤ K :=
      ((hSmono x).ge_of_tendsto (hL.tendsto_at hx) n).trans (hK ⟨x, hx, rfl⟩)
    have key (x : X) (hx : x ∈ S) {n m : ℕ} (hnm : n ≤ m) :
        ∏ j ∈ Finset.Icc 1 m, (1 + ‖g j x‖) - ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖) ≤
          Real.exp K * (Real.exp (∑ j ∈ Finset.Icc 1 m, ‖g j x‖ -
            ∑ j ∈ Finset.Icc 1 n, ‖g j x‖) - 1) := by
      rw [hprod x hnm, hsum x hnm, add_sub_cancel_left]
      have hQn : ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖) ≤ Real.exp K :=
        (Real.prod_one_add_le_exp_sum _ (hnorm x)).trans (Real.exp_le_exp.2 (hSK x hx n))
      have htail := Real.prod_one_add_le_exp_sum (Finset.Ioc n m) (hnorm x)
      have htail1 : 1 ≤ ∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) :=
        Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (norm_nonneg _)
      calc (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) * ∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) -
            ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)
          = (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) * (∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) - 1) := by
            ring
        _ ≤ Real.exp K * (Real.exp (∑ j ∈ Finset.Ioc n m, ‖g j x‖) - 1) :=
            mul_le_mul hQn (by linarith) (by linarith) (Real.exp_pos K).le
    have hcauchy : UniformCauchySeqOn (fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + ‖g j x‖)) atTop
        S := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      -- A tail of `Σ_N` below `δ` gives a tail of `Q_N` below `ε`.
      set δ := Real.log (1 + ε / (2 * Real.exp K)) with hδ
      have hK0 := Real.exp_pos K
      have hεK : 0 < ε / (2 * Real.exp K) := by positivity
      have hδpos : 0 < δ := Real.log_pos (by linarith)
      have hexpδ : Real.exp K * (Real.exp δ - 1) < ε := by
        rw [hδ, Real.exp_log (by linarith), add_sub_cancel_left,
          show Real.exp K * (ε / (2 * Real.exp K)) = ε / 2 by field_simp]
        linarith
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hL.uniformCauchySeqOn δ hδpos
      refine ⟨N, fun m hm n hn x hx => ?_⟩
      have hS := hN m hm n hn x hx
      rw [Real.dist_eq] at hS ⊢
      have bound : ∀ {a b : ℕ}, a ≤ b → |∑ j ∈ Finset.Icc 1 b, ‖g j x‖ -
          ∑ j ∈ Finset.Icc 1 a, ‖g j x‖| < δ →
          |∏ j ∈ Finset.Icc 1 b, (1 + ‖g j x‖) - ∏ j ∈ Finset.Icc 1 a, (1 + ‖g j x‖)| < ε := by
        intro a b hab habS
        rw [abs_of_nonneg (sub_nonneg.2 (hQmono x hab))]
        rw [abs_of_nonneg (sub_nonneg.2 (hSmono x hab))] at habS
        refine (key x hx hab).trans_lt (lt_of_le_of_lt ?_ hexpδ)
        exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.2 habS.le])
          (Real.exp_pos K).le
      rcases le_total n m with hnm | hmn
      · exact bound hnm hS
      · rw [abs_sub_comm]
        exact bound hmn (by rwa [abs_sub_comm])
    exact (UniformApproximation.exists_uniformLimit_iff_tendsto_supNormOn_sub
      (F := fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + ‖g j x‖)) (S := S)).2
      ((UniformApproximation.uniformCauchySeqOn_iff_tendsto_supNormOn_sub
        (F := fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + ‖g j x‖)) (S := S)).1 hcauchy)

/-- **Uniform convergence tests for products of complex-valued functions, in supremum errors.**
Let $S$ be a subset of a set $X$, let $g_n : X \to \mathbb{C}$ for $n \ge 1$, and let
$\Sigma_N(x) = \sum_{n=1}^N |g_n(x)|$ and $Q_N(x) = \prod_{n=1}^N (1 + |g_n(x)|)$. Uniform
convergence is measured by the supremum errors $\sup_{x \in S} |F_N(x) - F(x)|$, taken in
$[0, \infty]$.

1. If $\sup_{x \in S} |Q_N(x) - Q(x)| \to 0$ for some $Q : X \to \mathbb{R}$, then
   $\sup_{x \in S} |\Sigma_N(x) - L(x)| \to 0$ for some $L : X \to \mathbb{R}$.
2. If $\sup_{x \in S} |\Sigma_N(x) - L(x)| \to 0$ and $\sup_{x \in S} |L(x)|$ is finite, then
   $\sup_{x \in S} |Q_N(x) - Q(x)| \to 0$ for some $Q : X \to \mathbb{R}$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.1,
Definition 8.1.6 and Proposition 8.1.7, p. 198)][lebl2026gcca]; the proof, posed there as
Exercise 8.1.1, is derived here. -/
theorem tendsto_supNormOn_sum_norm_and_prod_one_add_norm {X : Type*} {S : Set X}
    {g : ℕ → X → ℂ} :
    ((∃ Q : X → ℝ, Tendsto
        (fun N => supNormOn ((fun x => ∏ n ∈ Finset.Icc 1 N, (1 + ‖g n x‖)) - Q) S) atTop
          (𝓝 0)) →
      ∃ L : X → ℝ, Tendsto
        (fun N => supNormOn ((fun x => ∑ n ∈ Finset.Icc 1 N, ‖g n x‖) - L) S) atTop (𝓝 0)) ∧
    ∀ L : X → ℝ,
      Tendsto (fun N => supNormOn ((fun x => ∑ n ∈ Finset.Icc 1 N, ‖g n x‖) - L) S) atTop
        (𝓝 0) →
      supNormOn L S ≠ ⊤ →
      ∃ Q : X → ℝ, Tendsto
        (fun N => supNormOn ((fun x => ∏ n ∈ Finset.Icc 1 N, (1 + ‖g n x‖)) - Q) S) atTop
          (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tendstoUniformlyOn_sum_norm_and_prod_one_add_norm (S := S) (g := g)
  refine ⟨fun ⟨Q, hQ⟩ => ?_, fun L hL hfin => ?_⟩
  · obtain ⟨L, hL⟩ :=
      h1 ⟨Q, UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.2 hQ⟩
    exact ⟨L, UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.1 hL⟩
  · -- A finite supremum norm bounds `L` above on `S`.
    have hbdd : BddAbove (L '' S) := by
      refine ⟨(supNormOn L S).toReal, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hle : ENNReal.ofReal ‖L x‖ ≤ supNormOn L S :=
        le_iSup (fun y : S => ENNReal.ofReal ‖L y‖) ⟨x, hx⟩
      calc L x ≤ ‖L x‖ := Real.le_norm_self _
        _ = (ENNReal.ofReal ‖L x‖).toReal := (ENNReal.toReal_ofReal (norm_nonneg _)).symm
        _ ≤ (supNormOn L S).toReal := ENNReal.toReal_mono hfin hle
    obtain ⟨Q, hQ⟩ :=
      h2 L (UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.2 hL) hbdd
    exact ⟨Q, UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.1 hQ⟩
