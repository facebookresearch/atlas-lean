/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.CyclicBestResponse
import Mathlib.Tactic

/-! Examples for self-play by the regularized best response in the cyclic preference among three
answers, with the uniform reference, at the weight $p = 1$, where each answer is preferred to the
next one with probability $1$. The threshold $\tau^* = 1/(2\sqrt 3)$ then lies between $1/4$ and
$1/2$.

* The weights: $P(0, 1) = 1$, $P(1, 0) = 0$, $P(2, 0) = 1$.
* At $\tau = 1$, the best response to a policy is uniform exactly when the policy is uniform.
* At $\tau = 1/2 > \tau^*$, the iterates from every policy within some squared distance $r > 0$ of
  the uniform policy approach it geometrically.
* At $\tau = 1/4$, with $0 < 1/4 < \tau^*$, the iterates from the point mass on answer $0$, which
  is not the uniform policy, do not converge to any vector.

The second example holds for every policy and the last for every vector of three reals; every other
hypothesis is proved. -/

namespace CSLibExtTest.MachineLearning.PreferenceGame.CyclicBestResponse

open Filter Topology Cslib.MachineLearning.PreferenceGame
  Cslib.MachineLearning.PreferenceGame.CyclicBestResponse

/-- The weights of the cyclic preference at $p = 1$. -/
example : cyclicPreference 1 0 1 = 1 ∧ cyclicPreference 1 1 0 = 0 ∧ cyclicPreference 1 2 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cyclicPreference]

/-- At $p = 1$ and $\tau = 1$, the best response to a policy is uniform exactly when the policy is
uniform. -/
example (π : PMF (Fin 3)) :
    bestResponse (cyclicPreference 1) (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) 1 π =
        Cslib.Probability.PMF.uniformOfFintype (Fin 3) ↔
      π = Cslib.Probability.PMF.uniformOfFintype (Fin 3) :=
  bestResponse_eq_uniform_iff (by norm_num) one_pos π

-- The threshold at `p = 1` lies between `1/4` and `1/2`.
private theorem threshold_bounds : 1 / 4 < |2 * (1 : ℝ) - 1| / (2 * Real.sqrt 3) ∧
    |2 * (1 : ℝ) - 1| / (2 * Real.sqrt 3) < 1 / 2 := by
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : |2 * (1 : ℝ) - 1| = 1 := by norm_num
  rw [h0]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- At $p = 1$ and $\tau = 1/2$, the iterates from every policy within some squared distance
$r > 0$ of the uniform policy approach it geometrically. -/
example : ∃ r > 0, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ π : PMF (Fin 3),
    ∑ y, ((π y).toReal - 1 / 3) ^ 2 ≤ r → ∀ t : ℕ,
      ∑ y, (((bestResponse (cyclicPreference 1)
        (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) (1 / 2))^[t] π y).toReal - 1 / 3) ^ 2 ≤
        c ^ t * ∑ y, ((π y).toReal - 1 / 3) ^ 2 :=
  exists_geometric_of_lt threshold_bounds.2

/-- At $p = 1$ and $\tau = 1/4$, the iterates from the point mass on answer $0$ do not converge to
any vector. -/
example (L : Fin 3 → ℝ) : ¬ ∀ y, Tendsto (fun t : ℕ ↦ (((bestResponse (cyclicPreference 1)
    (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) (1 / 4))^[t] (PMF.pure 0)) y).toReal)
      atTop (𝓝 (L y)) := by
  refine not_tendsto_iterate (by norm_num) threshold_bounds.1 ?_ L
  intro h
  have := congrArg (fun q : PMF (Fin 3) ↦ q 1) h
  simp [Cslib.Probability.PMF.uniformOfFintype_apply] at this
  exact ENNReal.inv_ne_zero.2 (by simp) this.symm

end CSLibExtTest.MachineLearning.PreferenceGame.CyclicBestResponse
