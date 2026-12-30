/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AverageRewardPolicyGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Tests for the average-reward policy gradient

Two states and two actions. State `1` pays `1` and state `0` pays `0`, whatever the action. In
state `0`, action `0` stays and action `1` moves to state `1`; in state `1`, action `0` moves to
state `0` and action `1` moves to either state with probability `1/2`.

* The policy `π_θ` plays action `0` with probability `θ` in both states (clamped to `[0, 1]`). For
  `0 ≤ θ ≤ 1` its stationary distribution is `((1 + θ)/(3 - θ), 2(1 - θ)/(3 - θ))` and its average
  reward is `G(θ) = 2(1 - θ)/(3 - θ)`, with `G'(1/2) = -16/25`; the gradient formula with `g = 2/5`,
  `h = (0, 4/5)` at `θ = 1/2` gives the same derivative.
* The difference formula between the policy that always plays `0` (average reward `0`, with
  `h = (0, 1)`) and the policy that always plays `1` (stationary distribution `(1/3, 2/3)`)
  gives the average reward `2/3` of the second policy.
* For `0 ≤ γ < 1`, a probability vector `μ` and a policy differentiable at the point, the gradient
  of `∑ μ V^π` follows by dividing the average-reward gradient by `1 - γ`: restarting from `μ` with
  probability `1 - γ` gives the averaged discounted occupancy as the unique stationary distribution,
  average reward `(1 - γ) ∑ μ V^π`, bias `V^π` and relative action values `Q^π`.
* For row-stochastic `P w` differentiable at `w₀`, with unique stationary law `κ` there and any
  stationary selection nearby, put `g = κ ⬝ᵥ f` for a fixed reward `f` and take `h - P(w₀) h = f -
  g`. The derivative of the stationary average is `κ ⬝ᵥ (P' *ᵥ h)`: policies play the rows and
  relative action values are `f(s) - g + h(a)`.
-/

open Filter Topology Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.AverageRewardPolicyGradientTests

open StochasticPolicy

-- The decision process of the tests.
private noncomputable def mdp : MDP (Fin 2) (Fin 2) ℝ where
  reward s _ := if s = 1 then 1 else 0
  prob s a y := if s = 0 then (if a = y then 1 else 0)
    else if a = 0 then (if y = 0 then 1 else 0) else 1 / 2

private theorem mdp_stochastic : mdp.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [mdp]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [mdp]

/-! ### The derivative of the average reward -/

-- The probability of action `0`, clamped to `[0, 1]`.
private noncomputable def p (θ : ℝ) : ℝ := min (max θ 0) 1

private theorem p_nonneg (θ : ℝ) : 0 ≤ p θ := le_min (le_max_right θ 0) zero_le_one

private theorem p_le_one (θ : ℝ) : p θ ≤ 1 := min_le_right _ _

private noncomputable def pol (θ : ℝ) : StochasticPolicy (Fin 2) (Fin 2) :=
  mix (p θ) (p_nonneg θ) (p_le_one θ) (ofDet fun _ => 1) (ofDet fun _ => 0)

private theorem pol_prob (θ : ℝ) (s a : Fin 2) :
    (pol θ).prob s a = if a = 0 then p θ else 1 - p θ := by
  fin_cases a <;> simp [pol, mix_prob, ofDet_prob]

-- The transition probabilities of `π_θ`.
private theorem kernel (θ : ℝ) (s y : Fin 2) : policyKernel mdp (pol θ) s y =
    ![![p θ, 1 - p θ], ![(1 + p θ) / 2, (1 - p θ) / 2]] s y := by
  fin_cases s <;> fin_cases y <;> simp [policyKernel, Fin.sum_univ_two, pol_prob, mdp] <;> ring

private theorem reward (θ : ℝ) (s : Fin 2) :
    policyReward mdp (pol θ) s = if s = 1 then 1 else 0 := by
  fin_cases s <;> simp [policyReward, Fin.sum_univ_two, pol_prob, mdp]

-- The stationary distribution of `π_θ`.
private noncomputable def dist (θ : ℝ) : Fin 2 → ℝ :=
  ![(1 + p θ) / (3 - p θ), 2 * (1 - p θ) / (3 - p θ)]

private theorem dist_stationary (θ : ℝ) : (∀ s, 0 ≤ dist θ s) ∧ ∑ s, dist θ s = 1 ∧
    ∀ y, ∑ s, dist θ s * policyKernel mdp (pol θ) s y = dist θ y := by
  have h0 := p_nonneg θ
  have h1 := p_le_one θ
  have h3 : (3 - p θ) ≠ 0 := by linarith
  refine ⟨fun s => ?_, ?_, fun y => ?_⟩
  · fin_cases s <;> simp only [dist] <;> apply div_nonneg <;> norm_num <;> linarith
  · simp only [Fin.sum_univ_two, dist, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← add_div, div_eq_one_iff_eq h3]
    ring
  · simp only [Fin.sum_univ_two, kernel]
    fin_cases y <;> simp [dist] <;> field_simp <;> ring

private theorem p_half : p (1 / 2) = 1 / 2 := by norm_num [p]

private theorem p_half' : p 2⁻¹ = 2⁻¹ := by norm_num [p]

-- At `θ = 1/2` the stationary distribution is unique.
private theorem dist_unique (d' : Fin 2 → ℝ) (_ : ∀ s, 0 ≤ d' s) (h1 : ∑ s, d' s = 1)
    (h : ∀ y, ∑ s, d' s * policyKernel mdp (pol (1 / 2)) s y = d' y) : d' = dist (1 / 2) := by
  have e := h 0
  simp only [Fin.sum_univ_two, kernel, p_half] at e h1
  norm_num at e
  funext s
  fin_cases s <;> simp [dist, p_half'] <;> norm_num <;> linarith

-- The derivatives of the action probabilities at `θ = 1/2`.
private noncomputable def D (_ a : Fin 2) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (if a = 0 then 1 else -1)

private theorem hasDerivAt_p : HasDerivAt p 1 (1 / 2) := by
  refine (hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with θ hθ
  simp [p, max_eq_left hθ.1.le, min_eq_left hθ.2.le]

private theorem pol_deriv (s a : Fin 2) :
    HasFDerivAt (fun θ => (pol θ).prob s a) (D s a) (1 / 2) := by
  simp only [pol_prob]
  fin_cases a
  · simpa [D] using hasDerivAt_p.hasFDerivAt
  · simpa [D] using (hasDerivAt_p.const_sub 1).hasFDerivAt

-- The gradient formula gives `G'(1/2) = -16/25`, the derivative of `2(1 - θ)/(3 - θ)`.
example : HasDerivAt (fun θ => ∑ s, dist θ s * policyReward mdp (pol θ) s) (-16 / 25) (1 / 2) ∧
    HasDerivAt (fun θ : ℝ => 2 * (1 - θ) / (3 - θ)) (-16 / 25) (1 / 2) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∑ s, dist θ s * policyReward mdp (pol θ) s = 2 * (1 - θ) / (3 - θ) := by
  obtain ⟨-, -, hgrad⟩ := average_reward_policy_gradient mdp_stochastic pol_deriv
    (Eventually.of_forall dist_stationary) dist_unique
  have heval : ∀ s, (2 / 5 : ℝ) + ![0, 4 / 5] s = policyReward mdp (pol (1 / 2)) s +
      ∑ y, policyKernel mdp (pol (1 / 2)) s y * ![0, 4 / 5] y := by
    intro s
    fin_cases s <;> simp [Fin.sum_univ_two, kernel, reward, p_half'] <;> norm_num
  have h := (hgrad _ _ heval).hasDerivAt
  refine ⟨?_, ?_, fun θ hθ => ?_⟩
  · convert h using 1
    simp [Fin.sum_univ_two, D, dist, p_half', mdp]
    norm_num
  · have h3 : (3 : ℝ) - 1 / 2 ≠ 0 := by norm_num
    convert ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1 |>.const_mul 2).div
      ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 3) h3 using 1
    · rfl
    · simp only [id]
      norm_num
  · have hp : p θ = θ := by simp [p, max_eq_left hθ.1, min_eq_left hθ.2]
    simp [dist, reward, hp]

/-! ### One application of the difference formula -/

-- From the policy that always plays `0` (average reward `0`, bias `(0, 1)`), the formula gives
-- the average reward `2/3` of the policy that always plays `1` under its stationary
-- distribution `(1/3, 2/3)`.
example : ∑ s, ![1 / 3, 2 / 3] s * policyReward mdp (ofDet fun _ => 1) s =
    ∑ s, ![1 / 3, 2 / 3] s * ∑ a, ((ofDet fun _ => (1 : Fin 2)).prob s a -
      (ofDet fun _ => (0 : Fin 2)).prob s a) *
        (mdp.reward s a - 0 + ∑ y, mdp.prob s a y * ![0, 1] y) ∧
    ∑ s, ![1 / 3, 2 / 3] s * policyReward mdp (ofDet fun _ => 1) s = (2 / 3 : ℝ) := by
  have heval : ∀ s, (0 : ℝ) + ![0, 1] s = policyReward mdp (ofDet fun _ => 0) s +
      ∑ y, policyKernel mdp (ofDet fun _ => 0) s y * ![0, 1] y := by
    intro s
    fin_cases s <;> simp [Fin.sum_univ_two, policyReward, policyKernel, ofDet_prob, mdp]
  have hstat : ∀ y, ∑ s, ![1 / 3, 2 / 3] s * policyKernel mdp (ofDet fun _ => 1) s y =
      ![(1 : ℝ) / 3, 2 / 3] y := by
    intro y
    fin_cases y <;> simp [Fin.sum_univ_two, policyKernel, ofDet_prob, mdp] <;> norm_num
  have h := (average_reward_difference heval).1 _ _ (by simp [Fin.sum_univ_two]; norm_num) hstat
  rw [sub_zero] at h
  refine ⟨h, ?_⟩
  rw [h]
  simp [Fin.sum_univ_two, ofDet_prob, mdp]
  norm_num

/-! ### The discounted policy gradient theorem as a special case -/

section Discounted

variable {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {M : MDP S A ℝ} {γ : ℝ}

-- For `0 ≤ γ < 1`, discounted occupancy solves `d(y) = (1 - γ) 1[s₀ = y] + γ ∑ s, d(s) P_π(s, y)`.
private theorem occupancy_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (s₀ y : S) :
    occupancy hM hγ0 hγ1 π s₀ y = (1 - γ) * (if s₀ = y then 1 else 0) +
      γ * ∑ s, occupancy hM hγ0 hγ1 π s₀ s * policyKernel M π s y := by
  have hP := policyKernel_mem hM π
  have hW : mrpValue (policyKernel M π) hP hγ0 hγ1 (Pi.single y 1) = fun s =>
      (if s = y then 1 else 0) +
        γ * mrpValue (policyKernel M π) hP hγ0 hγ1 (fun s => policyKernel M π s y) s := by
    refine (eq_mrpValue hP hγ0 hγ1 fun s => ?_).symm
    rw [mrpValue_eq hP hγ0 hγ1 (fun s => policyKernel M π s y) s]
    simp only [Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_left_comm _ γ, ← Finset.mul_sum]
  have hsum := sum_visitation_mul hP hγ0 hγ1 (fun s => policyKernel M π s y) s₀
  simp only [occupancy, visitation] at hsum ⊢
  rw [hW, hsum]
  beta_reduce
  split_ifs <;> ring

-- For `0 ≤ γ < 1` and a probability law `μ`, restarting from `μ` with probability `1 - γ`
-- gives average reward `(1 - γ) ∑ μ V^π` and bias `V^π`.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s, μ s = 1) {π : E → StochasticPolicy S A} {x : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun t => (π t).prob s a) (D s a) x) :
    HasFDerivAt (fun t => policyObjective hM hγ0 hγ1 μ (π t))
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) •
        ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • D s a) x := by
  have hγ : 0 < 1 - γ := by linarith
  -- the process with restarts
  set M' : MDP S A ℝ :=
    { reward := M.reward, prob := fun s a y => (γ * M.prob s a y + (1 - γ) * μ y) }
  have hM' : M'.Stochastic := ⟨fun s a y => add_nonneg (mul_nonneg hγ0 (hM.1 s a y))
    (mul_nonneg hγ.le (hμ0 y)), fun s a => by
      simp only [M', Finset.sum_add_distrib, ← Finset.mul_sum, hM.2, hμ1]
      ring⟩
  have hK : ∀ (ρ : StochasticPolicy S A) s y,
      policyKernel M' ρ s y = γ * policyKernel M ρ s y + (1 - γ) * μ y := fun ρ s y => by
    simp only [policyKernel, M', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · rw [← Finset.sum_mul, sum_prob, one_mul]
  -- its stationary distributions are the averaged discounted occupancies
  set d : E → S → ℝ := fun t s => ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π t) s₀ s
  have hd1 : ∀ t, ∑ s, d t s = 1 := fun t => by
    simp only [d]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, sum_occupancy, hμ1]
  have hd : ∀ t, (∀ s, 0 ≤ d t s) ∧ ∑ s, d t s = 1 ∧
      ∀ y, ∑ s, d t s * policyKernel M' (π t) s y = d t y := fun t => by
    refine ⟨fun s => Finset.sum_nonneg fun s₀ _ => mul_nonneg (hμ0 s₀)
      (occupancy_nonneg hM hγ0 hγ1 _ s₀ s), hd1 t, fun y => ?_⟩
    simp only [hK, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hd1, one_mul]
    simp only [d, occupancy_eq hM hγ0 hγ1 (π t) _ y, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ i x, μ i * occupancy hM hγ0 hγ1 (π t) i x * (γ * policyKernel M (π t) x y) =
        μ i * (γ * (occupancy hM hγ0 hγ1 (π t) i x * policyKernel M (π t) x y)) :=
      fun i x => by ring
    simp only [e]
    ring
  -- the chain of `π x` is a stochastic matrix
  have hP0 : ∀ s y, 0 ≤ policyKernel M (π x) s y := fun s y =>
    Finset.sum_nonneg fun a _ => mul_nonneg (prob_nonneg _ s a) (hM.1 s a y)
  have hP1 : ∀ s, ∑ y, policyKernel M (π x) s y = 1 := fun s => by
    simp only [policyKernel]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hM.2, sum_prob]
  -- with restarts, the stationary distribution at `x` is unique: the difference of two
  -- solves `δ = γ δ P_π`, so its absolute sum is at most `γ` times itself
  have huniq : ∀ d' : S → ℝ, (∀ s, 0 ≤ d' s) → ∑ s, d' s = 1 →
      (∀ y, ∑ s, d' s * policyKernel M' (π x) s y = d' y) → d' = d x := by
    intro d' _ hd'1 hd'
    obtain ⟨-, hdx1, hdx⟩ := hd x
    have hδ : ∀ y, d' y - d x y =
        γ * ∑ s, (d' s - d x s) * policyKernel M (π x) s y := fun y => by
      have h1 := hd' y
      have h2 := hdx y
      simp only [hK, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hd'1, hdx1, one_mul,
        mul_left_comm _ γ, ← Finset.mul_sum] at h1 h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
      linarith
    have hle : ∀ y, |d' y - d x y| ≤
        γ * ∑ s, |d' s - d x s| * policyKernel M (π x) s y := fun y => by
      rw [hδ y, abs_mul, abs_of_nonneg hγ0]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun s _ => ?_)) hγ0
      rw [abs_mul, abs_of_nonneg (hP0 s y)]
    have htot : ∑ y, |d' y - d x y| ≤ γ * ∑ s, |d' s - d x s| := by
      refine (Finset.sum_le_sum fun y _ => hle y).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP1, mul_one]
    have hnn := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => abs_nonneg (d' s - d x s)
    have h0 : ∑ s, |d' s - d x s| = 0 := by nlinarith
    funext s
    have := (Finset.sum_eq_zero_iff_of_nonneg fun s (_ : s ∈ Finset.univ) =>
      abs_nonneg (d' s - d x s)).1 h0 s (Finset.mem_univ s)
    rw [abs_eq_zero, sub_eq_zero] at this
    exact this
  -- the evaluation at `x`: gain `(1 - γ) V(μ)` and bias `V`
  have hR : ∀ ρ : StochasticPolicy S A, policyReward M' ρ = policyReward M ρ := fun _ => rfl
  have heval : ∀ s, (1 - γ) * ∑ s₀, μ s₀ * stochValue M γ hM hγ0 hγ1 (π x) s₀ +
      stochValue M γ hM hγ0 hγ1 (π x) s = policyReward M' (π x) s +
        ∑ y, policyKernel M' (π x) s y * stochValue M γ hM hγ0 hγ1 (π x) y := fun s => by
    have hV := mrpValue_eq (policyKernel_mem hM (π x)) hγ0 hγ1 (policyReward M (π x)) s
    simp only [hK, hR, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp only [stochValue] at hV ⊢
    linarith
  obtain ⟨-, -, hgrad⟩ := average_reward_policy_gradient hM' hD (Eventually.of_forall hd) huniq
  have h := (hgrad _ _ heval).const_mul ((1 - γ)⁻¹)
  -- the average reward is `(1 - γ)` times the objective, and the relative action values are the
  -- action values
  have hobj : ∀ t, ∑ s, d t s * policyReward M' (π t) s =
      (1 - γ) * policyObjective hM hγ0 hγ1 μ (π t) := fun t => by
    have hv : ∀ s₀, ∑ s, occupancy hM hγ0 hγ1 (π t) s₀ s * policyReward M (π t) s =
        (1 - γ) * stochValue M γ hM hγ0 hγ1 (π t) s₀ := fun s₀ =>
      sum_visitation_mul (policyKernel_mem hM (π t)) hγ0 hγ1 (policyReward M (π t)) s₀
    simp only [d, hR, policyObjective, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, hv]
    ring
  have hq : ∀ s a, M'.reward s a - (1 - γ) * ∑ s₀, μ s₀ * stochValue M γ hM hγ0 hγ1 (π x) s₀ +
      ∑ y, M'.prob s a y * stochValue M γ hM hγ0 hγ1 (π x) y =
        stochQValue hM hγ0 hγ1 (π x) s a := fun s a => by
    simp only [M', stochQValue, qValue, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    ring
  simp only [hobj, hq] at h
  simpa [inv_mul_cancel_left₀ hγ.ne'] using h

end Discounted

/-! ### The derivative of a stationary average as a special case -/

section StationaryAverage

open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

-- The rows of a row-stochastic matrix, as a stochastic policy whose actions are the next states.
private noncomputable def rowPolicy {P : Matrix S S ℝ} (hP0 : ∀ s t, 0 ≤ P s t)
    (hP1 : ∀ s, ∑ t, P s t = 1) : StochasticPolicy S S := fun s =>
  { weights := Finsupp.equivFunOnFinite.symm (P s)
    nonneg := fun t => by simpa using hP0 s t
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simpa using hP1 s }

-- The decision process whose action is the next state and whose reward depends on the state.
private noncomputable def nextStateMDP (f : S → ℝ) : MDP S S ℝ where
  reward s _ := f s
  prob _ a y := if a = y then 1 else 0

private theorem nextStateMDP_stochastic (f : S → ℝ) : (nextStateMDP f).Stochastic :=
  ⟨fun _ _ _ => by simp only [nextStateMDP]; split_ifs <;> norm_num,
    fun _ a => by simp [nextStateMDP]⟩

-- For row-stochastic `P` differentiable at the point, with unique stationary law `κ` there,
-- any stationary selection nearby, fixed `f` and `h - P h = f - κ ⬝ᵥ f`, the stationary
-- average has derivative `κ ⬝ᵥ (P' *ᵥ h)`.
example {P : ℝ → Matrix S S ℝ} {P' : Matrix S S ℝ} {w₀ : ℝ} (hP0 : ∀ w s t, 0 ≤ P w s t)
    (hP1 : ∀ w s, ∑ t, P w s t = 1) (hP : ∀ s t, HasDerivAt (fun w => P w s t) (P' s t) w₀)
    {κ : ℝ → S → ℝ}
    (hκ : ∀ᶠ w in 𝓝 w₀, (∀ s, 0 ≤ κ w s) ∧ ∑ s, κ w s = 1 ∧ κ w ᵥ* P w = κ w)
    (huniq : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P w₀ = v → v = κ w₀)
    {f h : S → ℝ} (hh : h - P w₀ *ᵥ h = f - fun _ => κ w₀ ⬝ᵥ f) :
    HasDerivAt (fun w => κ w ⬝ᵥ f) (κ w₀ ⬝ᵥ (P' *ᵥ h)) w₀ := by
  set π : ℝ → StochasticPolicy S S := fun w => rowPolicy (hP0 w) (hP1 w)
  have hprob : ∀ w s a, (π w).prob s a = P w s a := fun w s a => by
    simp [π, rowPolicy, prob]
  have hK : ∀ w s y, policyKernel (nextStateMDP f) (π w) s y = P w s y := fun w s y => by
    simp [policyKernel, hprob, nextStateMDP]
  have hR : ∀ w s, policyReward (nextStateMDP f) (π w) s = f s := fun w s => by
    simp [policyReward, hprob, nextStateMDP, ← Finset.sum_mul, hP1]
  have hD : ∀ s a, HasFDerivAt (fun w => (π w).prob s a)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (P' s a)) w₀ := fun s a =>
    (hP s a).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w => hprob w s a)
  obtain ⟨-, -, hgrad⟩ := average_reward_policy_gradient (nextStateMDP_stochastic f) hD
    (hκ.mono fun w hw => ⟨hw.1, hw.2.1, fun y => by simp only [hK]; exact congrFun hw.2.2 y⟩)
    (fun v hv0 hv1 hv => huniq v hv0 hv1 (funext fun y => by
      have := hv y
      simp only [hK] at this
      exact this))
  have heval : ∀ s, κ w₀ ⬝ᵥ f + h s = policyReward (nextStateMDP f) (π w₀) s +
      ∑ y, policyKernel (nextStateMDP f) (π w₀) s y * h y := fun s => by
    have := congrFun hh s
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at this
    simp only [hR, hK, dotProduct]
    linarith
  -- the rows of the derivative sum to zero
  have hrow : ∀ s, ∑ a, P' s a = 0 := fun s =>
    (HasDerivAt.fun_sum fun a _ => hP s a).unique
      ((hasDerivAt_const w₀ (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => hP1 w s))
  have hd := (hgrad _ _ heval).hasDerivAt
  convert hd using 1
  · funext w
    simp only [dotProduct, hR]
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul, one_mul, dotProduct, Matrix.mulVec, nextStateMDP, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hrow, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end StationaryAverage

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.AverageRewardPolicyGradientTests
