/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two states that look the same

An agent sees the same observation in two different states, so a policy that depends only on the
current observation acts in the same way in both. This file computes, in a two-state example, how
much this costs and what helps: randomness or a clock.

The example has two states `0` and `1` with the same observation, two actions `a` and `b` and a
real number `R`: in state `0`, `a` earns `R` and leads to state `1`, `b` earns `-R` and stays in
`0`; in state `1`, `b` earns `R` and leads to `0`, `a` earns `-R` and stays in `1`. The start is `0`
or `1` with probability `1/2` each, and the discount is `γ` with `0 ≤ γ < 1`.

* A policy without memory plays `a` with the same probability `p` at every step; its value is
  `-γ R (1 - 2 p)² / (1 - γ)`. For `R ≥ 0` it lies between `-γ R / (1 - γ)` and `0`; for `R > 0`
  and `γ > 0` the value `0` is reached exactly by the fair coin `p = 1/2`, and the value
  `-γ R / (1 - γ)` exactly by the two deterministic policies `p = 0` and `p = 1`.
* The policy that plays `a, b, a, b, …`, which looks only at the time, has value `γ R / (1 - γ)`,
  for every `R`; for `R ≥ 0` no policy that does not see the state, with or without memory or
  randomness, has a larger value.
* For `R ≥ 0`, when the state is seen, the optimal value is `R / (1 - γ)` in both states, and the
  policy that plays `a` in state `0` and `b` in state `1` attains it.

## Statements

* `aliased_memoryless_value`: the value of the policies without memory.
* `aliased_clock_value`: a clock is enough.
* `aliased_state_seen_value`: the value when the state is seen.

## References

* S. P. Singh, T. Jaakkola and M. I. Jordan, *Learning Without State-Estimation in Partially
  Observable Markovian Decision Processes*, Proceedings of the Eleventh International Conference
  on Machine Learning (ICML), 1994 (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Two states that look the same.** Let $R$ be a real number. The states are $0$ and $1$, the
actions $a$ and $b$, and there is a single observation. In state $0$, $a$ earns $R$ and $b$ earns
$-R$; in state $1$, $b$ earns $R$ and $a$ earns $-R$. From either state, action $a$ leads to state
$1$ and action $b$ to state $0$.

Source: introduced here. -/
noncomputable def aliasedPOMDP (R : ℝ) : POMDP (Fin 2) Bool Unit ℝ where
  reward s a := if decide (s = 0) = a then R else -R
  prob _ a s' := if s' = (if a then 1 else 0) then 1 else 0
  obs _ _ _ := 1

/-- **The transitions and observations of the two states that look the same are probabilities.** For
every real $R$, the transition weights and the observation weights of the process with two states
that look the same are nonnegative and sum to $1$.

Source: derived here. -/
theorem aliasedPOMDP_stochastic (R : ℝ) : (aliasedPOMDP R).Stochastic := by
  refine ⟨⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩, fun _ _ _ ↦ zero_le_one, fun _ _ ↦ ?_⟩
  · simp only [aliasedPOMDP]; split_ifs <;> norm_num
  · cases a <;> simp [aliasedPOMDP]
  · simp [aliasedPOMDP]

universe u

section Steps

variable {S A O : Type u} [Fintype S] [Fintype A] [Fintype O]

omit [Fintype S] [Fintype A] [Fintype O] in
-- The state of the last step of a trajectory is the state its prefix ends in.
private theorem stateAt_last (j : ℕ) (τ : Trajectory S A O (j + 1)) :
    Trajectory.stateAt (j + 1) τ (Fin.last j) = Trajectory.last j τ.1 := by
  simp [Trajectory.stateAt]

omit [Fintype S] [Fintype A] [Fintype O] in
-- The action of the last step of a trajectory is the action appended last.
private theorem actionAt_last (j : ℕ) (τ : Trajectory S A O (j + 1)) :
    Trajectory.actionAt (j + 1) τ (Fin.last j) = τ.2.1 := by
  simp [Trajectory.actionAt]

-- One step of the trajectory weights: summing out the observation leaves the policy's mass on
-- the action times the probability of the next state.
private theorem sum_weight_succ (M : POMDP S A O ℝ) (hM : M.Stochastic) (b₀ : S → ℝ)
    (π : ObsPolicy A O) (j : ℕ) (f : Trajectory S A O j → A → S → ℝ) :
    ∑ τ : Trajectory S A O (j + 1), M.weight b₀ π (j + 1) τ * f τ.1 τ.2.1 τ.2.2.1 =
      ∑ τ : Trajectory S A O j, M.weight b₀ π j τ *
        ∑ a, (π.actionLaw j (Trajectory.obsHistory j τ) a).toReal *
          ∑ s', M.prob (Trajectory.last j τ) a s' * f τ a s' := by
  change (∑ q : Trajectory S A O j × (A × S × O),
    M.weight b₀ π (j + 1) q * f q.1 q.2.1 q.2.2.1) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp only [POMDP.weight]
  have e : ∀ o, M.weight b₀ π j τ * (π.actionLaw j (Trajectory.obsHistory j τ) a).toReal *
      M.prob (Trajectory.last j τ) a s' * M.obs a s' o * f τ a s' =
      M.weight b₀ π j τ * ((π.actionLaw j (Trajectory.obsHistory j τ) a).toReal *
        (M.prob (Trajectory.last j τ) a s' * f τ a s')) * M.obs a s' o := fun o ↦ by ring
  simp only [e, ← Finset.mul_sum, hM.2.2 a s', mul_one]

-- The expected reward of the step of index `i`, the summand of the discounted value.
private noncomputable def stepReward (M : POMDP S A O ℝ) (b₀ : S → ℝ) (π : ObsPolicy A O)
    (i : ℕ) : ℝ :=
  ∑ τ : Trajectory S A O (i + 1), M.weight b₀ π (i + 1) τ *
    M.reward (Trajectory.stateAt (i + 1) τ (Fin.last i)) (Trajectory.actionAt (i + 1) τ
      (Fin.last i))

-- The expected reward of a step, from the weights of the trajectories before it.
private theorem stepReward_eq (M : POMDP S A O ℝ) (hM : M.Stochastic) (b₀ : S → ℝ)
    (π : ObsPolicy A O) (i : ℕ) :
    stepReward M b₀ π i = ∑ τ : Trajectory S A O i, M.weight b₀ π i τ *
      ∑ a, (π.actionLaw i (Trajectory.obsHistory i τ) a).toReal *
        M.reward (Trajectory.last i τ) a := by
  simp only [stepReward, stateAt_last, actionAt_last]
  rw [sum_weight_succ M hM b₀ π i (fun τ a _ ↦ M.reward (Trajectory.last i τ) a)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_mul, hM.1.2, one_mul]

-- Every expected reward lies between the smallest and the largest reward.
private theorem stepReward_mem (M : POMDP S A O ℝ) (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : (∀ s, 0 ≤ b₀ s) ∧ ∑ s, b₀ s = 1) (π : ObsPolicy A O) {R : ℝ}
    (hR : ∀ s a, |M.reward s a| ≤ R) (i : ℕ) : |stepReward M b₀ π i| ≤ R := by
  have hw := POMDP.weight_nonneg M π hM hb₀.1 (i + 1)
  have hs := POMDP.sum_weight M π hM hb₀.2 (i + 1)
  rw [abs_le]
  constructor
  · calc -R = ∑ τ : Trajectory S A O (i + 1), M.weight b₀ π (i + 1) τ * -R := by
          rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ stepReward M b₀ π i := Finset.sum_le_sum fun τ _ ↦
          mul_le_mul_of_nonneg_left (abs_le.1 (hR _ _)).1 (hw τ)
  · calc stepReward M b₀ π i ≤ ∑ τ : Trajectory S A O (i + 1), M.weight b₀ π (i + 1) τ * R :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (abs_le.1 (hR _ _)).2 (hw τ)
      _ = R := by rw [← Finset.sum_mul, hs, one_mul]

end Steps

-- A discounted series whose first term is zero and whose other terms are all equal to `c`.
private theorem tsum_pow_mul_of_const {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (e : ℕ → ℝ)
    (h0 : e 0 = 0) (hs : ∀ n, e (n + 1) = c) : ∑' n, γ ^ n * e n = γ * c / (1 - γ) := by
  have hfun : (fun n ↦ γ ^ (n + 1) * e (n + 1)) = fun n ↦ γ * c * γ ^ n := by
    funext n; rw [hs, pow_succ]; ring
  have h1 : (1 - γ) ≠ 0 := by linarith
  rw [tsum_eq_zero_add' (by rw [hfun]; exact (summable_geometric_of_lt_one hγ0 hγ1).mul_left _),
    hfun, tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, h0]
  field_simp
  ring

-- A discounted series whose first term is zero and whose terms are bounded by `R` is at most
-- `γ R / (1 - γ)`.
private theorem tsum_pow_mul_le {γ R : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (e : ℕ → ℝ)
    (h0 : e 0 = 0) (hb : ∀ n, |e n| ≤ R) : ∑' n, γ ^ n * e n ≤ γ * R / (1 - γ) := by
  have hg := (summable_geometric_of_lt_one hγ0 hγ1).mul_left (γ * R)
  have hle : ∀ n, γ ^ (n + 1) * e (n + 1) ≤ γ * R * γ ^ n := fun n ↦ by
    have := mul_le_mul_of_nonneg_left (abs_le.1 (hb (n + 1))).2
      (mul_nonneg (pow_nonneg hγ0 n) hγ0)
    rw [pow_succ]; linarith
  have hsum : Summable fun n ↦ γ ^ (n + 1) * e (n + 1) := by
    refine Summable.of_norm_bounded hg fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _), pow_succ]
    have := mul_le_mul_of_nonneg_left (hb (n + 1)) (mul_nonneg (pow_nonneg hγ0 n) hγ0)
    linarith
  have h1 : (1 - γ) ≠ 0 := by linarith
  rw [tsum_eq_zero_add' hsum, h0, mul_zero, zero_add]
  calc ∑' n, γ ^ (n + 1) * e (n + 1) ≤ ∑' n, γ * R * γ ^ n :=
        Summable.tsum_le_tsum hle hsum hg
    _ = γ * R / (1 - γ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1]; field_simp

-- The uniform initial belief on the two states is a probability distribution.
private theorem uniform_belief : (∀ _s : Fin 2, (0 : ℝ) ≤ 1 / 2) ∧ ∑ _s : Fin 2, (1 / 2 : ℝ) = 1 :=
  ⟨fun _ ↦ by norm_num, by norm_num⟩

-- The first expected reward is zero for every policy: the first action does not depend on the
-- state, and the two states give opposite rewards to each action.
private theorem stepReward_zero (R : ℝ) (π : ObsPolicy Bool Unit) :
    stepReward (aliasedPOMDP R) (fun _ ↦ 1 / 2) π 0 = 0 := by
  rw [stepReward_eq _ (aliasedPOMDP_stochastic R)]
  simp [POMDP.weight, Trajectory.last, Fin.sum_univ_two, aliasedPOMDP]
  ring

-- For a policy whose law depends only on the time, the expected value of a function of the
-- state after one more step depends only on the law of the action at that step.
private theorem sum_weight_succ_last (R : ℝ) (κ : ℕ → PMF Bool) (j : ℕ) (g : Fin 2 → ℝ) :
    ∑ τ : Trajectory (Fin 2) Bool Unit (j + 1),
      (aliasedPOMDP R).weight (fun _ ↦ 1 / 2) ⟨fun t _ ↦ κ t⟩ (j + 1) τ *
        g (Trajectory.last (j + 1) τ) = (κ j true).toReal * g 1 + (κ j false).toReal * g 0 := by
  have h := sum_weight_succ (aliasedPOMDP R) (aliasedPOMDP_stochastic R) (fun _ ↦ 1 / 2)
    ⟨fun t _ ↦ κ t⟩ j (fun _ _ s' ↦ g s')
  simp only at h
  rw [show (∑ τ : Trajectory (Fin 2) Bool Unit (j + 1),
      (aliasedPOMDP R).weight (fun _ ↦ 1 / 2) ⟨fun t _ ↦ κ t⟩ (j + 1) τ *
        g (Trajectory.last (j + 1) τ)) = ∑ τ : Trajectory (Fin 2) Bool Unit (j + 1),
      (aliasedPOMDP R).weight (fun _ ↦ 1 / 2) ⟨fun t _ ↦ κ t⟩ (j + 1) τ * g τ.2.2.1 from rfl, h]
  have hc : ∀ τ : Trajectory (Fin 2) Bool Unit j, ∑ a, (κ j a).toReal *
      ∑ s', (aliasedPOMDP R).prob (Trajectory.last j τ) a s' * g s' =
      (κ j true).toReal * g 1 + (κ j false).toReal * g 0 := fun τ ↦ by
    simp [aliasedPOMDP]
  simp only [hc, ← Finset.sum_mul,
    POMDP.sum_weight (aliasedPOMDP R) _ (aliasedPOMDP_stochastic R) uniform_belief.2, one_mul]

-- For a policy whose law depends only on the time, the expected reward of each later step.
private theorem stepReward_succ (R : ℝ) (κ : ℕ → PMF Bool) (j : ℕ) :
    stepReward (aliasedPOMDP R) (fun _ ↦ 1 / 2) ⟨fun t _ ↦ κ t⟩ (j + 1) =
      (κ j true).toReal * ((κ (j + 1) true).toReal * -R + (κ (j + 1) false).toReal * R) +
        (κ j false).toReal * ((κ (j + 1) true).toReal * R + (κ (j + 1) false).toReal * -R) := by
  rw [stepReward_eq _ (aliasedPOMDP_stochastic R)]
  have h := sum_weight_succ_last R κ j
    (fun s ↦ ∑ a, (κ (j + 1) a).toReal * (aliasedPOMDP R).reward s a)
  rw [h]
  simp [aliasedPOMDP]

/-- **In this two-state example with a uniform start and discount $0 \le \gamma < 1$, the memoryless
policy playing $a$ with probability $p$ has value $-\gamma R(1 - 2p)^2/(1 - \gamma)$; for $R \ge 0$,
among memoryless policies the fair coin is best and the deterministic policies are worst.** Consider
two states $0$ and $1$ that give the same observation, two actions $a$ and $b$, and a real number
$R$. In state $0$, action $a$ earns $R$ and leads to state $1$, and action $b$ earns $-R$ and stays
in state $0$; in state $1$, action $b$ earns $R$ and leads to state $0$, and action $a$ earns $-R$
and stays in state $1$. The start is $0$ or $1$ with probability $1/2$ each, and the value of a
policy is the expected sum of the rewards discounted by $\gamma$, with $0 \le \gamma < 1$. A policy
without memory plays $a$ with the same probability $p$ at every step. Then:

1. its value is $-\gamma R (1 - 2p)^2 / (1 - \gamma)$;
2. if $R \ge 0$, its value lies between $-\gamma R / (1 - \gamma)$ and $0$;
3. if $R > 0$ and $\gamma > 0$, its value is $0$ if and only if $p = 1/2$, and it is
   $-\gamma R / (1 - \gamma)$ if and only if $p = 0$ or $p = 1$.

Source: that the best policy without memory of a partially observable process may need randomness,
and can then do much better than every deterministic policy without memory, is shown by S. P. Singh,
T. Jaakkola and M. I. Jordan, *Learning Without State-Estimation in Partially Observable Markovian
Decision Processes*, Proceedings of the Eleventh International Conference on Machine Learning
(ICML), 1994 (not read; unverified). Derived here: the values in this example, with their proofs. -/
theorem aliased_memoryless_value {R γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let V : PMF Bool → ℝ := fun q ↦
      (aliasedPOMDP R).discountedValue (fun _ ↦ 1 / 2) ⟨fun _ _ ↦ q⟩ γ
    (∀ q : PMF Bool, V q = -(γ * R * (1 - 2 * (q true).toReal) ^ 2 / (1 - γ))) ∧
    (0 ≤ R → ∀ q : PMF Bool, -(γ * R / (1 - γ)) ≤ V q ∧ V q ≤ 0) ∧
    (0 < R → 0 < γ → ∀ q : PMF Bool,
      (V q = 0 ↔ (q true).toReal = 1 / 2) ∧
      (V q = -(γ * R / (1 - γ)) ↔ (q true).toReal = 0 ∨ (q true).toReal = 1)) := by
  intro V
  have h1 : 0 < 1 - γ := by linarith
  have hval : ∀ q : PMF Bool, V q = -(γ * R * (1 - 2 * (q true).toReal) ^ 2 / (1 - γ)) := by
    intro q
    have hq : (q true).toReal + (q false).toReal = 1 := by
      simpa using MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one q
    change ∑' j, γ ^ j * stepReward (aliasedPOMDP R) (fun _ ↦ 1 / 2) ⟨fun _ _ ↦ q⟩ j = _
    rw [tsum_pow_mul_of_const hγ0 hγ1 _ (stepReward_zero R _)
      (c := -(R * (1 - 2 * (q true).toReal) ^ 2)) fun n ↦ ?_]
    · ring
    · have h := stepReward_succ R (fun _ ↦ q) n
      beta_reduce at h
      rw [h, show (q false).toReal = 1 - (q true).toReal by linarith]
      ring
  -- The mass `p` of the action `a` lies in `[0, 1]`, so `(1 - 2 p)² ≤ 1`.
  have hp : ∀ q : PMF Bool, 0 ≤ (q true).toReal ∧ (q true).toReal ≤ 1 := fun q ↦ by
    have hq : (q true).toReal + (q false).toReal = 1 := by
      simpa using MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one q
    exact ⟨ENNReal.toReal_nonneg, by linarith [@ENNReal.toReal_nonneg (q false)]⟩
  have hd : ∀ q : PMF Bool, (1 - 2 * (q true).toReal) ^ 2 ≤ 1 := fun q ↦ by
    nlinarith [hp q]
  -- The value is `-(γ R / (1 - γ)) (1 - 2 p)²`.
  have hV : ∀ q : PMF Bool, V q = -(γ * R / (1 - γ)) * (1 - 2 * (q true).toReal) ^ 2 :=
    fun q ↦ by rw [hval q]; ring
  refine ⟨hval, fun hR q ↦ ?_, fun hR hγ q ↦ ?_⟩
  · have hK : 0 ≤ γ * R / (1 - γ) := div_nonneg (mul_nonneg hγ0 hR) h1.le
    rw [hV q]
    constructor
    · nlinarith [hd q, sq_nonneg (1 - 2 * (q true).toReal)]
    · nlinarith [sq_nonneg (1 - 2 * (q true).toReal)]
  · have hK : 0 < γ * R / (1 - γ) := div_pos (mul_pos hγ hR) h1
    rw [hV q]
    constructor
    · constructor
      · intro h
        have h0 : (1 - 2 * (q true).toReal) ^ 2 = 0 := by
          rcases mul_eq_zero.1 h with h | h
          · linarith
          · exact h
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
        linarith
      · intro h; rw [h]; norm_num
    · constructor
      · intro h
        have h0 : 4 * ((q true).toReal * ((q true).toReal - 1)) = 0 := by
          have : (1 - 2 * (q true).toReal) ^ 2 = 1 := by
            have hne : -(γ * R / (1 - γ)) ≠ 0 := by linarith
            exact mul_left_cancel₀ hne (h.trans (mul_one _).symm)
          linear_combination this
        rcases mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by norm_num)) with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h) <;> rw [h] <;> ring

/-- **In this two-state example with a uniform start and discount $0 \le \gamma < 1$, alternating
the actions starting with $a$ gives value $\gamma R/(1 - \gamma)$, maximal among policies that do
not see the state when $R \ge 0$.** Consider two states $0$ and $1$ that give the same observation,
two actions $a$ and $b$, and a real number $R$. In state $0$, action $a$ earns $R$ and leads to
state $1$, and action $b$ earns $-R$ and stays in state $0$; in state $1$, action $b$ earns $R$ and
leads to state $0$, and action $a$ earns $-R$ and stays in state $1$. The start is $0$ or $1$ with
probability $1/2$ each, and the value of a policy is the expected sum of the rewards discounted by
$\gamma$, with $0 \le \gamma < 1$. Then:

1. the policy that plays $a$ at even times and $b$ at odd times has value
   $\gamma R / (1 - \gamma)$;
2. if $R \ge 0$, every policy that chooses its actions from the past actions and observations,
   possibly at random, but does not see the state, has value at most $\gamma R / (1 - \gamma)$.

Source: derived here. -/
theorem aliased_clock_value {R γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (aliasedPOMDP R).discountedValue (fun _ ↦ 1 / 2)
        ⟨fun t _ ↦ PMF.pure (decide (t % 2 = 0))⟩ γ = γ * R / (1 - γ) ∧
      (0 ≤ R → ∀ π : ObsPolicy Bool Unit,
        (aliasedPOMDP R).discountedValue (fun _ ↦ 1 / 2) π γ ≤ γ * R / (1 - γ)) := by
  refine ⟨?_, fun hR π ↦ ?_⟩
  · change ∑' j, γ ^ j * stepReward (aliasedPOMDP R) (fun _ ↦ 1 / 2)
      ⟨fun t _ ↦ PMF.pure (decide (t % 2 = 0))⟩ j = _
    rw [tsum_pow_mul_of_const hγ0 hγ1 _ (stepReward_zero R _) (c := R) fun n ↦ ?_]
    have h := stepReward_succ R (fun t ↦ PMF.pure (decide (t % 2 = 0))) n
    beta_reduce at h
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn' : (n + 1) % 2 = 1 := by omega
      simp [PMF.pure_apply, hn, hn']
    · have hn' : (n + 1) % 2 = 0 := by omega
      simp [PMF.pure_apply, hn, hn']
  · refine tsum_pow_mul_le hγ0 hγ1 _ (stepReward_zero R π) fun n ↦
      stepReward_mem _ (aliasedPOMDP_stochastic R) uniform_belief π (fun s a ↦ ?_) n
    simp only [aliasedPOMDP]
    split_ifs <;> simp [abs_of_nonneg hR]

/-- **In this two-state example with $R \ge 0$ and discount $0 \le \gamma < 1$, the optimal value
when the state is seen is $R/(1 - \gamma)$ in both states.** Consider two states $0$ and $1$, two
actions $a$ and $b$, and a real number $R \ge 0$. In state $0$, action $a$ earns $R$ and leads to
state $1$, and action $b$ earns $-R$ and stays in state $0$; in state $1$, action $b$ earns $R$ and
leads to state $0$, and action $a$ earns $-R$ and stays in state $1$. Let $0 \le \gamma < 1$ be a
discount factor. Then:

1. the optimal discounted value is $R / (1 - \gamma)$ in both states;
2. the policy that plays $a$ in state $0$ and $b$ in state $1$ has discounted value
   $R / (1 - \gamma)$ in both states.

Source: derived here. -/
theorem aliased_state_seen_value {R γ : ℝ} (hR : 0 ≤ R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ s, optimalValue (aliasedPOMDP R).toMDP γ (aliasedPOMDP_stochastic R).1 hγ0 hγ1 s =
        R / (1 - γ)) ∧
      ∀ s, policyValue (aliasedPOMDP R).toMDP γ (aliasedPOMDP_stochastic R).1 hγ0 hγ1
        (fun s ↦ decide (s = 0)) s = R / (1 - γ) := by
  have hM := (aliasedPOMDP_stochastic R).1
  have h1 : 1 - γ ≠ 0 := by linarith
  -- The action values against the constant `R / (1 - γ)`.
  have hq : ∀ s a, qValue (aliasedPOMDP R).toMDP γ (fun _ ↦ R / (1 - γ)) s a =
      (aliasedPOMDP R).reward s a + γ * (R / (1 - γ)) := fun s a ↦ by
    simp only [qValue]; rw [← Finset.sum_mul, hM.2 s a, one_mul]
  have hfix : R + γ * (R / (1 - γ)) = R / (1 - γ) := by field_simp; ring
  -- The action `a` in state `0` and `b` in state `1` earns `R`, the other action `-R`.
  have hgood : ∀ s : Fin 2, (aliasedPOMDP R).reward s (decide (s = 0)) = R := fun s ↦ by
    simp [aliasedPOMDP]
  have hle : ∀ s a, (aliasedPOMDP R).reward s a ≤ R := fun s a ↦ by
    simp only [aliasedPOMDP]; split_ifs <;> linarith
  constructor
  · intro s
    have hb : bellman (aliasedPOMDP R).toMDP γ (fun _ ↦ R / (1 - γ)) = fun _ ↦ R / (1 - γ) := by
      funext s
      simp only [bellman]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun a _ ↦ ?_
        rw [hq]; linarith [hle s a]
      · calc R / (1 - γ) = qValue (aliasedPOMDP R).toMDP γ (fun _ ↦ R / (1 - γ)) s
              (decide (s = 0)) := by rw [hq, hgood]; linarith
          _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ _)
    exact (congrFun (eq_optimalValue_of_bellman_eq hM hγ0 hγ1 hb) s).symm
  · intro s
    have hp : policyBellman (aliasedPOMDP R).toMDP γ (fun s ↦ decide (s = 0))
        (fun _ ↦ R / (1 - γ)) = fun _ ↦ R / (1 - γ) := by
      funext s
      simp only [policyBellman]
      rw [hq, hgood]; linarith
    exact (congrFun (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _ hp) s).symm

end Cslib.Algorithms.Lean.MarkovDecision
