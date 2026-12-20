/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.GibbsZeroTemperature

/-!
# Fixed-temperature Gibbs law and zero-temperature concentration

For a real energy on a finite nonempty space, the Gibbs law is stationary for the
Metropolis–Hastings step with a symmetric proposal at each positive temperature.
As the temperature decreases to zero, the law becomes uniform on the global minimizers.
-/

public section

namespace Cslib.MachineLearning.Sampling.SimulatedAnnealing

open Filter Topology
open scoped ENNReal

/-- **Fixed-temperature Gibbs law and zero-temperature concentration.** Let $S$ be a finite
nonempty set, $V : S \to \mathbb R$ an energy and $S^*$ its set of global minimizers. For
$T > 0$ write $\pi_T(x) = e^{-V(x)/T}/\sum_{y \in S} e^{-V(y)/T}$.

For a symmetric proposal $Q$ and $Q(x,y)>0$, the Metropolis–Hastings acceptance probability
from $x$ to $y$ with target $\pi_T$ is $\min\{1,e^{-(V(y)-V(x))/T}\}$. The Metropolis–Hastings
step equals the annealing step at $T$, satisfies detailed balance with $\pi_T$ and leaves
$\pi_T$ stationary.

As $T \to 0^+$, $\pi_T(S^*) \to 1$ and the point masses converge to $1/|S^*|$ on $S^*$ and
zero elsewhere. For $x \notin S^*$ and $s \in S^*$, the ratio $\pi_T(x)/\pi_T(s)$ equals
$e^{-(V(x)-V(s))/T}$ and tends to zero.

Source: [D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*
(§3.2.1 and Example 3.2)][levin2009markov] (not read; unverified). -/
theorem gibbs_fixedTemperature_and_zeroTemperature {S : Type*} [Fintype S] [Nonempty S]
    (V : S → ℝ) :
    (∀ T : ℝ, 0 < T → ∀ Q : S → PMF S, (∀ x y, Q x y = Q y x) →
      (∀ x y, Arc Q x y → mhAccept (gibbs V T) Q x y =
        min 1 (ENNReal.ofReal (Real.exp (-(V y - V x) / T)))) ∧
      annealStep Q V T = mhStep (gibbs V T) Q ∧
      (∀ x y, gibbs V T x * mhStep (gibbs V T) Q x y =
        gibbs V T y * mhStep (gibbs V T) Q y x) ∧
      (gibbs V T).bind (mhStep (gibbs V T) Q) = gibbs V T) ∧
    Tendsto (fun T => (gibbs V T).toOuterMeasure (globalMinSet V)) (𝓝[>] 0) (𝓝 1) ∧
    (∀ x, Tendsto (fun T => gibbs V T x) (𝓝[>] 0)
      (𝓝 ((globalMinSet V).indicator (fun _ => ((globalMinSet V).ncard : ℝ≥0∞)⁻¹) x))) ∧
    ∀ x ∉ globalMinSet V, ∀ s ∈ globalMinSet V,
      (∀ T : ℝ, 0 < T → gibbs V T x / gibbs V T s =
        ENNReal.ofReal (Real.exp (-(V x - V s) / T))) ∧
      Tendsto (fun T => gibbs V T x / gibbs V T s) (𝓝[>] 0) (𝓝 0) := by
  have ratio (T : ℝ) (x y : S) : gibbs V T x / gibbs V T y =
      ENNReal.ofReal (Real.exp (-(V x - V y) / T)) := by
    simp only [gibbs, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_div_of_pos (Real.softmax_pos _ _), Real.softmax, Real.softmax,
      div_div_div_cancel_right₀ (Real.sum_exp_pos _).ne', ← Real.exp_sub, ← sub_div,
      neg_sub_neg, neg_sub]
  refine ⟨?_, tendsto_gibbs_globalMinSet V, tendsto_gibbs_apply V, ?_⟩
  · intro T hT Q hQ
    refine ⟨?_, annealStep_eq_mhStep Q V hQ hT, mh_detailedBalance _ _, bind_mhStep _ _⟩
    intro x y hxy
    rw [mhAccept, hQ y x, ENNReal.mul_div_mul_right _ _ hxy (PMF.apply_ne_top _ _), ratio]
  · intro x hx s hs
    refine ⟨fun T _ => ratio T x s, ?_⟩
    have hlt : V s < V x := lt_of_not_ge fun h => hx fun y => h.trans (hs y)
    have h := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr hlt))
    simp_rw [ratio]
    simpa only [Function.comp_def, div_eq_mul_inv, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp h)

end Cslib.MachineLearning.Sampling.SimulatedAnnealing
