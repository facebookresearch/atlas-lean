/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.MinimaxQLearning
public import CSLibExtTest.MachineLearning.StochasticApproximation.QLearningTests
public import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Tests for Q-learning with a non-expansive summary and for minimax Q-learning

* With the maximum over the actions as the summary, the first theorem gives the convergence of
  tabular Q-learning to the optimal action values, exactly as `ae_tendsto_optimalQ` states it.
* With the action value of a fixed deterministic policy as the summary, the limit is the action
  value `r(s, a) + γ Σ_y P(y | s, a) V^π(y)` of the policy.
* Matching pennies with discount `1/2`: one state; the row player receives `1` when the two
  coins match, and play stays in the state. The value is `1` and the limit action values are
  `3/2` on the diagonal and `1/2` off it. Minimax Q-learning with harmonic steps at every pair,
  zero noise and no delays converges to them, and the values of its stage games converge to `1`.
* Two updates of minimax Q-learning from `0` with step `1/2`, at the two diagonal pairs, with
  exact numbers: after them the stage game has value `1/4`.
-/

@[expose] public section

namespace Cslib.MachineLearning.MinimaxQLearningTests

open MeasureTheory Filter Topology
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.QLearning
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.MachineLearning.ContractionTests Cslib.MachineLearning.QLearningTests
open MathlibExt.GameTheory.StochasticValue MathlibExt.GameTheory.ZeroSumLP Convexity Matrix

/-! ### The maximum: tabular Q-learning -/

-- The maximum over a finite nonempty set is non-expansive.
private theorem abs_sup'_sub_le {A : Type*} [Fintype A] [Nonempty A] (q q' : A → ℝ) (d : ℝ)
    (h : ∀ u, |q u - q' u| ≤ d) :
    |Finset.univ.sup' Finset.univ_nonempty q - Finset.univ.sup' Finset.univ_nonempty q'| ≤ d := by
  have one : ∀ q q' : A → ℝ, (∀ u, q u ≤ q' u + d) →
      Finset.univ.sup' Finset.univ_nonempty q ≤ Finset.univ.sup' Finset.univ_nonempty q' + d :=
    fun q q' h => Finset.sup'_le _ _ fun u _ => by
      linarith [h u, Finset.le_sup' q' (Finset.mem_univ u)]
  rw [abs_le]
  constructor
  · linarith [one q' q fun u => by linarith [(abs_le.1 (h u)).1]]
  · linarith [one q q' fun u => by linarith [(abs_le.1 (h u)).2]]

/-- With the maximum as the summary, the theorem gives tabular Q-learning, as stated in the
module on Q-learning. -/
example {Ω S A : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} {γ : ℝ} {α w : S × A → ℕ → Ω → ℝ} {τ : S × A → S × A → ℕ → Ω → ℕ}
    {x : ℕ → Ω → S × A → ℝ} {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (qBellman M γ : (S × A → ℝ) → S × A → ℝ) α w τ x)
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  have hF : summaryQBellman M γ (fun _ q => Finset.univ.sup' Finset.univ_nonempty q) =
      qBellman M γ := rfl
  rw [← hF] at hx
  obtain ⟨Qstar, hfix, huniq, hconv⟩ := ae_tendsto_summaryQBellman hM hγ0 hγ1
    (fun _ => abs_sup'_sub_le) hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas hw hα01 hα_div
    hα_sq
  rwa [← huniq _ (by rw [hF]; exact qBellman_optimalQ hM hγ0 hγ1)] at hconv

/-! ### The action of a fixed policy: evaluation -/

/-- With the action value of a fixed deterministic policy `π` at the next state as the summary,
the limit is the action value of `π`. -/
example {Ω S A : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A]
    {M : MDP S A ℝ} {γ : ℝ} {π : S → A} {α w : S × A → ℕ → Ω → ℝ}
    {τ : S × A → S × A → ℕ → Ω → ℕ} {x : ℕ → Ω → S × A → ℝ} {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (summaryQBellman M γ fun y q => q (π y)) α w τ x)
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop
      (𝓝 fun p => qValue M γ (policyValue M γ hM hγ0 hγ1 π) p.1 p.2) := by
  obtain ⟨Qstar, hfix, huniq, hconv⟩ := ae_tendsto_summaryQBellman hM hγ0 hγ1
    (fun y q q' d h => h (π y)) hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas hw hα01 hα_div
    hα_sq
  have hQπ : summaryQBellman M γ (fun y q => q (π y))
      (fun p => qValue M γ (policyValue M γ hM hγ0 hγ1 π) p.1 p.2) =
        fun p => qValue M γ (policyValue M γ hM hγ0 hγ1 π) p.1 p.2 := by
    funext p
    have h := policyBellman_policyValue hM hγ0 hγ1 π
    simp only [summaryQBellman, qValue]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    exact congrFun h y
  rwa [← huniq _ hQπ] at hconv

/-! ### Matching pennies with discount `1/2` -/

-- The uniform lottery on two moves.
private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1/2) (by intro; norm_num) (by norm_num [Fin.sum_univ_two])

-- One state; the row player receives `1` when the coins match; play stays in the state.
private def pennies : MDP Unit (Fin 2 × Fin 2) ℝ :=
  ⟨fun _ u => if u.1 = u.2 then 1 else 0, fun _ _ _ => 1⟩

private theorem pennies_stochastic : pennies.Stochastic := by
  refine ⟨fun _ _ _ => zero_le_one, fun _ _ => ?_⟩
  change ∑ _ : Unit, (1 : ℝ) = 1
  simp

-- The value of the stochastic game is `1`.
private theorem update_pennies :
    update (m := fun _ => 2) (n := fun _ => 2) (fun s i j => pennies.reward s (i, j))
      (fun s i j t => 1/2 * pennies.prob s (i, j) t) (fun _ => 1) = fun _ => 1 := by
  funext s
  apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
  · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, pennies, half, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, pennies, half, Fin.sum_univ_two]

-- Minimax Q-learning on matching pennies from `0`, with steps `α`, zero noise and no delays.
private noncomputable def penniesIterate (α : Unit × (Fin 2 × Fin 2) → ℕ → Unit → ℝ) :
    ℕ → Unit → Unit × (Fin 2 × Fin 2) → ℝ
  | 0, _, _ => 0
  | t + 1, ω, i => penniesIterate α t ω i + α i t ω *
      (summaryQBellman pennies (1/2) (fun _ => pairValue) (penniesIterate α t ω) i -
        penniesIterate α t ω i)

private theorem penniesIterate_hx (α : Unit × (Fin 2 × Fin 2) → ℕ → Unit → ℝ) :
    IsAsyncIteration (summaryQBellman pennies (1/2) (fun _ => pairValue)) α zeroProc noDelay
      (penniesIterate α) := by
  intro t ω i
  simp only [penniesIterate, zeroProc, add_zero]
  rfl

/-- **Minimax Q-learning on matching pennies.** With harmonic steps at every pair, zero noise
and no delays, the action values converge to `3/2` on the diagonal and `1/2` off it, and the
values of the stage games converge to the value `1` of the game. -/
example : ∀ᵐ ω ∂(Measure.dirac ()),
    Tendsto (fun t => penniesIterate harmonicStep t ω) atTop
      (𝓝 fun p => if p.2.1 = p.2.2 then 3/2 else 1/2) ∧
    Tendsto (fun t => pairValue fun u => penniesIterate harmonicStep t ω ((), u)) atTop
      (𝓝 1) := by
  obtain ⟨vstar, Qstar, -, huniq, hQ, hconv⟩ :=
    ae_tendsto_minimaxQ (μ := Measure.dirac ()) (ℱ := unitFiltration) (M := pennies)
      (γ := 1/2) (α := harmonicStep) (w := zeroProc) (τ := noDelay)
      (x := penniesIterate harmonicStep) (Ae := 0) (Be := 0) (Ce := 2) (by norm_num)
      (by norm_num) pennies_stochastic (by norm_num) (by norm_num)
      (penniesIterate_hx harmonicStep) (fun _ _ _ _ => le_rfl)
      (MeasureTheory.ae_of_all _ fun _ _ _ => Filter.tendsto_id)
      (stronglyMeasurable_unit _) (fun _ _ => stronglyMeasurable_unit _)
      (fun _ _ => stronglyMeasurable_unit _) (fun _ _ _ => measurable_const)
      (fun _ _ => sa_t_centered_zero fun _ => by simp)
      (MeasureTheory.ae_of_all _ fun ω i t => harmonicStep_mem i t ω)
      (MeasureTheory.ae_of_all _ fun ω i => harmonicStep_tendsto i ω)
      (MeasureTheory.ae_of_all _ fun ω i n => harmonicStep_sq_le i ω n)
  have hv : vstar = fun _ => 1 := (huniq _ update_pennies).symm
  have hQstar : Qstar = fun p => if p.2.1 = p.2.2 then 3/2 else 1/2 := by
    funext p
    obtain ⟨s, i, j⟩ := p
    rw [hQ s i j, hv]
    by_cases h : i = j <;> norm_num [pennies, h]
  rw [hQstar, hv] at hconv
  filter_upwards [hconv] with ω hω
  exact ⟨hω.1, hω.2 ()⟩

/-! ### Two updates with exact numbers -/

-- The action values `1/2` at the pair `(0, 0)` and `0` elsewhere.
private noncomputable def afterOne : Unit × (Fin 2 × Fin 2) → ℝ :=
  fun p => if p.2 = (0, 0) then 1/2 else 0

-- The action values `1/2` on the diagonal and `0` off it.
private noncomputable def afterTwo : Unit × (Fin 2 × Fin 2) → ℝ :=
  fun p => if p.2.1 = p.2.2 then 1/2 else 0

/-- From `0`, an update of the pair `(0, 0)` with step `1/2` gives `afterOne`: the target is the
reward `1` plus `1/2` times the value `0` of the zero stage game. -/
example : (fun p => (0 : ℝ) + (if p = ((), ((0 : Fin 2), (0 : Fin 2))) then 1/2 else 0) *
    (summaryQBellman pennies (1/2) (fun _ => pairValue) 0 p - 0)) = afterOne := by
  have h0 : pairValue (fun _ : Fin 2 × Fin 2 => (0 : ℝ)) = 0 := by
    apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
    · intro j; fin_cases j <;> simp [vecMul, dotProduct]
    · intro i; fin_cases i <;> simp [mulVec, dotProduct]
  funext p
  obtain ⟨⟨⟩, i, j⟩ := p
  simp only [summaryQBellman, Pi.zero_apply, afterOne, h0]
  fin_cases i <;> fin_cases j <;> norm_num [pennies]

/-- The stage game of `afterOne` has value `0`, so the update of the pair `(1, 1)` with step
`1/2` has target `1` and gives `afterTwo`, whose stage game has value `1/4`. -/
example : pairValue (fun u => afterOne ((), u)) = 0 ∧
    (fun p => afterOne p + (if p = ((), ((1 : Fin 2), (1 : Fin 2))) then 1/2 else 0) *
      (summaryQBellman pennies (1/2) (fun _ => pairValue) afterOne p - afterOne p)) =
        afterTwo ∧
    pairValue (fun u => afterTwo ((), u)) = 1/4 := by
  have h1 : pairValue (fun u => afterOne ((), u)) = 0 := by
    apply (matrixGameValue_eq_of_certificate half (StdSimplex.single 1) ?_ ?_).1
    · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, afterOne, half, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [mulVec, dotProduct, afterOne, StdSimplex.weights_single,
        Finsupp.single_apply]
  refine ⟨h1, ?_, ?_⟩
  · funext p
    obtain ⟨⟨⟩, i, j⟩ := p
    simp only [summaryQBellman, Fintype.sum_unique, PUnit.default_eq_unit, h1]
    fin_cases i <;> fin_cases j <;> norm_num [pennies, afterOne, afterTwo]
  · apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
    · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, afterTwo, half, Fin.sum_univ_two]
    · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, afterTwo, half, Fin.sum_univ_two]

end Cslib.MachineLearning.MinimaxQLearningTests
