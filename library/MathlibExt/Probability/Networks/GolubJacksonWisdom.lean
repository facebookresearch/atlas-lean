/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Networks.DeGroot
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import MathlibExt.Probability.ConvergenceInProbability
import MathlibExt.Probability.Moments.WeightedSumVariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Wisdom of crowds for DeGroot consensus limits

Once the consensus is expressed as a weighted average, the criterion depends only on
its weights and the signal laws. The matrix assumptions identify the average with the
DeGroot limit via `MathlibExt.Probability.Networks.tendsto_degrootOpinion_consensus`.
-/

@[expose] public section

namespace WantedExt.Dynamics.GolubJacksonWisdomWanted

open Filter MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ConvergenceInProbability
open MathlibExt.Probability.Networks
open scoped Matrix

-- No primitivity is needed when the trajectories are already known to reach consensus.
private theorem consensus_limit_criterion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (π : (n : ℕ) → Fin (n + 1) → ℝ)
    (hπ0 : ∀ n i, 0 ≤ π n i) (hπ1 : ∀ n, ∑ i, π n i = 1)
    (hstat : ∀ n, π n ᵥ* T n = π n)
    (x : (n : ℕ) → Fin (n + 1) → Ω → ℝ)
    (hxmeas : ∀ n i, Measurable (x n i))
    (hxindep : ∀ n, iIndepFun (x n) P)
    (hxbounds : ∀ n i, ∀ᵐ ω ∂P, x n i ω ∈ Set.Icc (0 : ℝ) 1)
    (μ c C : ℝ) (hxmean : ∀ n i, ∫ ω, x n i ω ∂P = μ)
    (hc : 0 < c) (hxvar : ∀ n i, c ≤ variance (x n i) P ∧ variance (x n i) P ≤ C)
    (L : ℕ → Ω → ℝ) (hlim : ∀ n ω, Tendsto (degrootOpinion (T n) (fun i => x n i ω))
      atTop (nhds (fun _ => L n ω))) :
    TendstoInMeasure P L atTop (fun _ => μ) ↔
      Tendsto (fun n => ⨆ i, π n i) atTop (nhds 0) := by
  -- The stationary average is conserved, so it determines any consensus limit.
  let B (n : ℕ) (ω : Ω) := π n ⬝ᵥ (fun i => x n i ω)
  have hB : L = B := by
    funext n ω
    let y := fun i => x n i ω
    have hinv (t : ℕ) : π n ⬝ᵥ degrootOpinion (T n) y t = π n ⬝ᵥ y := by
      induction t with
      | zero => rw [degrootOpinion_zero]
      | succ t ih => rw [degrootOpinion_succ, Matrix.dotProduct_mulVec, hstat, ih]
    have hsum : Tendsto (fun t => π n ⬝ᵥ degrootOpinion (T n) y t) atTop
        (nhds (∑ i, π n i * L n ω)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_pi_nhds.mp (hlim n ω) i).const_mul (π n i)
    rw [← Finset.sum_mul, hπ1, one_mul] at hsum
    exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun t => (hinv t).symm)
  rw [hB]
  let m (n : ℕ) := ⨆ i, π n i
  have hm (n : ℕ) (i : Fin (n + 1)) : π n i ≤ m n :=
    le_ciSup (Finite.bddAbove_range _) i
  have hm0 (n : ℕ) : 0 ≤ m n := (hπ0 n 0).trans (hm n 0)
  have hx₂ (n : ℕ) (i : Fin (n + 1)) : MemLp (x n i) 2 P :=
    memLp_of_bounded (hxbounds n i) (hxmeas n i).aestronglyMeasurable 2
  have hB₂ (n : ℕ) : MemLp (B n) 2 P :=
    memLp_finsetSum Finset.univ (fun i _ => (hx₂ n i).const_mul (π n i))
  have hmean (n : ℕ) : ∫ ω, B n ω ∂P = μ := by
    unfold B dotProduct
    rw [integral_finsetSum _ (fun i _ => ((hx₂ n i).const_mul (π n i)).integrable (by norm_num))]
    simp only [integral_const_mul, hxmean, ← Finset.sum_mul, hπ1, one_mul]
  have hvar (n : ℕ) : variance (B n) P = ∑ i, π n i ^ 2 * variance (x n i) P :=
    variance_sum_const_mul_of_pairwise_indepFun (hx₂ n)
      (fun _ _ hij => (hxindep n).indepFun hij) (π n)
  change TendstoInMeasure P B atTop (fun _ => μ) ↔ Tendsto m atTop (nhds 0)
  constructor
  · intro h
    -- Boundedness upgrades convergence in probability to convergence of second moments.
    have hbound (n : ℕ) : ∀ᵐ ω ∂P, B n ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [ae_all_iff.mpr (hxbounds n)] with ω hω
      constructor
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ0 n i) (hω i).1
      · exact (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hπ0 n i) (hω i).2).trans_eq
          (hπ1 n)
    have hsecond : Tendsto (fun n => ∫ ω, B n ω ^ 2 ∂P) atTop (nhds (μ ^ 2)) := by
      refine tendsto_of_subseq_tendsto fun u hu => ?_
      obtain ⟨v, -, hv⟩ := (h.comp hu).exists_seq_tendsto_ae
      refine ⟨v, ?_⟩
      have hlim := tendsto_integral_of_dominated_convergence (μ := P)
        (F := fun k ω => B (u (v k)) ω ^ 2) (f := fun _ => μ ^ 2) (fun _ => 1)
        (fun k => ((hB₂ _).aestronglyMeasurable.pow 2)) (integrable_const _) (by
          intro k
          filter_upwards [hbound (u (v k))] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ hω.1 hω.2) (hv.mono fun _ hω => hω.pow 2)
      simpa using hlim
    have hv : Tendsto (fun n => variance (B n) P) atTop (nhds 0) := by
      simp_rw [variance_eq_sub (hB₂ _), hmean]
      have hzero := hsecond.sub_const (μ ^ 2)
      rw [sub_self] at hzero
      exact hzero
    -- One maximally influential agent contributes at least c times its squared weight.
    have hle (n : ℕ) : m n ≤ Real.sqrt (variance (B n) P / c) := by
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := π n)
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hc, hvar, show m n = π n i from hi.symm]
      exact (mul_le_mul_of_nonneg_left (hxvar n i).1 (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun j => π n j ^ 2 * variance (x n j) P)
          (fun _ _ => mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (Finset.mem_univ i))
    exact squeeze_zero hm0 hle (by simpa using (hv.div_const c).sqrt)
  · intro h
    -- The sum of squared weights is at most the largest weight, since they sum to one.
    have hle (n : ℕ) : variance (B n) P ≤ m n * C := by
      rw [hvar]
      calc
        _ ≤ ∑ i, m n * π n i * C := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hm n i) (hπ0 n i)) (hxvar n i).2
            (variance_nonneg _ _) (mul_nonneg (hm0 n) (hπ0 n i))
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hπ1, mul_one]
    have hv := squeeze_zero (fun n => variance_nonneg (B n) P) hle
      (by simpa using h.mul_const C)
    refine tendstoInMeasure_of_integral_eq_of_evariance
      (fun n => (hB₂ n).aestronglyMeasurable) hmean ?_
    simpa only [ofReal_variance (hB₂ _), ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hv

/-- **Golub–Jackson wisdom of crowds in DeGroot learning.** For each $n \in \mathbb{N}$,
let $T^{(n)}$ be a primitive row-stochastic real matrix on $n+1$ agents, and let
$\pi^{(n)}$ be a stationary probability vector, so $\pi_i^{(n)} \ge 0$,
$\sum_i \pi_i^{(n)} = 1$ and $(\pi^{(n)})^{\mathsf T} T^{(n)} = (\pi^{(n)})^{\mathsf T}$.
On a common probability space, let the signals $x_i^{(n)}$ be measurable and, for each $n$,
independent across agents, with values in $[0,1]$ almost surely and common mean $\mu$.
Assume uniform variance bounds $0 < c \le \operatorname{Var}(x_i^{(n)}) \le C$ for every
$n,i$, where $c,C$ are real constants. Then the DeGroot consensus limits
$\pi^{(n)} \cdot x^{(n)}$ converge to $\mu$ in probability if and only if
$\max_i \pi_i^{(n)} \to 0$ as $n \to \infty$.
The variance lower bound is uniform over both the networks and their agents.

Source: B. Golub and M. O. Jackson,
["Naive learning in social networks and the wisdom of crowds"](https://doi.org/10.1257/mic.2.1.112),
American Economic Journal: Microeconomics 2 (2010), no. 1, 112–149,
Proposition 1, Lemma 1, and Proposition 2. -/
public theorem degroot_consensus_tendstoInMeasure_iff_max_influence_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : ∀ n, T n ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hprim : ∀ n, (T n).IsPrimitive)
    (π : (n : ℕ) → Fin (n + 1) → ℝ)
    (hπ0 : ∀ n i, 0 ≤ π n i) (hπ1 : ∀ n, ∑ i, π n i = 1)
    (hstat : ∀ n, π n ᵥ* T n = π n)
    (x : (n : ℕ) → Fin (n + 1) → Ω → ℝ)
    (hxmeas : ∀ n i, Measurable (x n i))
    (hxindep : ∀ n, iIndepFun (x n) P)
    (hxbounds : ∀ n i, ∀ᵐ ω ∂P, x n i ω ∈ Set.Icc (0 : ℝ) 1)
    (μ c C : ℝ) (hxmean : ∀ n i, ∫ ω, x n i ω ∂P = μ)
    (hc : 0 < c) (hxvar : ∀ n i, c ≤ variance (x n i) P ∧ variance (x n i) P ≤ C) :
    TendstoInMeasure P (fun n ω => π n ⬝ᵥ (fun i => x n i ω)) atTop (fun _ => μ) ↔
      Tendsto (fun n => ⨆ i, π n i) atTop (nhds 0) := by
  apply consensus_limit_criterion P T π hπ0 hπ1 hstat x hxmeas hxindep hxbounds μ c C
    hxmean hc hxvar
  exact fun n ω => tendsto_degrootOpinion_consensus (hT n) (hprim n) (hπ0 n) (hπ1 n)
    (hstat n) (fun i => x n i ω)

end WantedExt.Dynamics.GolubJacksonWisdomWanted
