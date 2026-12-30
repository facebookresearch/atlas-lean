/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BestBehaviorPolicy
import Mathlib.Tactic.NormNum

/-!
# Tests for the best behavior policy for importance sampling

* One step with deterministic transitions: the target policy is uniform on two actions, which lead
  to the returns $1$ and $3$. The best behavior policy plays the second action with probability
  $3/4$, proportional to $\pi |G|$; the return has mean $2$ under the target policy, and the
  estimate has variance $0$ under the best behavior policy and variance $1$ under the target policy
  itself.
* No step: for every finite Markov decision process, target policy, start state and return, the
  estimate is the return at the start state and has variance $0$ under the best behavior policy.

The last example assumes that the transition probabilities are nonnegative and sum to $1$; every
hypothesis of the other examples is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BestBehavior

open Finset MathlibExt.Probability.FiniteProbability
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy
open Cslib.Algorithms.Lean.MarkovDecision.BestBehavior

-- the action `a` leads to the state `a`
private noncomputable def walk : MDP Bool Bool ℝ :=
  ⟨fun _ _ => 0, fun _ a s => if s = a then 1 else 0⟩

private lemma walk_stochastic : walk.Stochastic :=
  ⟨fun _ _ _ => by simp only [walk]; split_ifs <;> norm_num, fun _ a => by
    cases a <;> simp [walk]⟩

-- the uniform target policy
private noncomputable def uniform : HistoryPolicy fun _ : Bool => (Set.univ : Set Bool) :=
  ⟨fun _ _ => PMF.ofFintype (fun _ => 2⁻¹) (by
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)),
    fun _ _ _ ha => (ha (Set.mem_univ _)).elim⟩

private lemma uniform_toReal (t : ℕ) (h : History Bool Bool t) (a : Bool) :
    (uniform.actionLaw t h a).toReal = 1 / 2 := by
  simp [uniform, PMF.ofFintype_apply]

-- the return: `3` after the second action, `1` after the first
private def ret : History Bool Bool 1 → ℝ := fun h => if h.2.2 then 3 else 1

-- means under a policy of one step from the state `false`
private lemma expectation_one (b : HistoryPolicy fun _ : Bool => (Set.univ : Set Bool))
    (F : History Bool Bool 1 → ℝ) :
    expectation (fun h => (law walk walk_stochastic b false 1 h).toReal) F =
      (b.actionLaw 0 false true).toReal * F (false, true, true) +
        (b.actionLaw 0 false false).toReal * F (false, false, false) := by
  refine (sum_law_succ_mul walk walk_stochastic b false 0 (fun x a s => F (x, a, s))).trans ?_
  rw [Fintype.sum_eq_single (false : History Bool Bool 0) fun x hx => by
    rw [law_toReal_apply]
    simp [weight, factors, History.origin, hx]]
  rw [law_toReal_apply]
  simp [weight, factors, History.origin, walk]

-- the weight of an action for the best behavior policy at the start
private noncomputable def startWeight (a : Bool) : ℝ :=
  (uniform.actionLaw 0 false a).toReal * √(∑ s, walk.prob (History.last (A := Bool) 0 false) a s *
    momentToGo walk uniform ret (1 - (0 + 1)) (0 + 1) (false, a, s))

private lemma startWeight_eq (a : Bool) : startWeight a = if a then 3 / 2 else 1 / 2 := by
  have hm : ∀ h : History Bool Bool 1, momentToGo walk uniform ret 0 1 h = ret h ^ 2 :=
    fun h => dite_eq_left rfl
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [startWeight, uniform_toReal, Fintype.sum_bool, hm, hm]
  cases a <;> norm_num [walk, ret, History.last, h9]

/-- With the uniform target policy on two actions leading to the returns $1$ and $3$, the best
behavior policy plays the second action with probability $3/4$, proportional to $\pi |G|$. -/
example : ((bestBehavior walk uniform ret).actionLaw 0 false true).toReal = 3 / 4 := by
  have hsum : ∑ a, startWeight a = 2 := by
    rw [Fintype.sum_bool, startWeight_eq, startWeight_eq]
    norm_num
  have e : (bestBehavior walk uniform ret).actionLaw 0 false = PMF.ofFintype
      (fun a => ENNReal.ofReal (startWeight a / ∑ a, startWeight a)) _ :=
    dite_eq_right (show ¬ ∑ a, startWeight a = 0 by rw [hsum]; norm_num)
  rw [e]
  refine (show (ENNReal.ofReal (startWeight true / ∑ a, startWeight a)).toReal = 3 / 4 from ?_)
  rw [hsum, startWeight_eq, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- With the uniform target policy on two actions leading to the returns $1$ and $3$, the return has
mean $2$ under the target policy, and the estimate has variance $0$ under the best behavior policy.
-/
example : expectation (fun h => (law walk walk_stochastic uniform false 1 h).toReal) ret = 2 ∧
    variance (fun h => (law walk walk_stochastic (bestBehavior walk uniform ret) false 1 h).toReal)
      (fun h => isWeight uniform (bestBehavior walk uniform ret) 1 h * ret h) = 0 := by
  refine ⟨?_, (momentToGo_of_deterministic walk walk_stochastic
    (fun _ a => ⟨a, by simp [walk]⟩) uniform false ret).2.2 (Or.inl fun h => ?_)⟩
  · rw [expectation_one, uniform_toReal, uniform_toReal]
    norm_num [ret]
  · simp only [ret]
    split_ifs <;> norm_num

/-- With the uniform target policy on two actions leading to the returns $1$ and $3$, the estimate
has variance $1$ when the target policy itself plays. -/
example : variance (fun h => (law walk walk_stochastic uniform false 1 h).toReal)
    (fun h => isWeight uniform uniform 1 h * ret h) = 1 := by
  have hw : ∀ h : History Bool Bool 1, h.1 = false →
      isWeight uniform uniform 1 h = 1 := fun h _ => by
    simp [isWeight, uniform_toReal]
  have h1 := expectation_one uniform (fun _ => 1)
  rw [uniform_toReal, uniform_toReal] at h1
  norm_num [expectation] at h1
  rw [variance_eq_sub h1, expectation_one, expectation_one, uniform_toReal, uniform_toReal,
    hw _ rfl, hw _ rfl]
  norm_num [ret]

/-- With no step, the estimate is the return at the start state and has variance $0$ under the best
behavior policy. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}
    (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available) (s₀ : S)
    (G : History S A 0 → ℝ) :
    variance (fun h => (law M hM (bestBehavior M π G) s₀ 0 h).toReal)
      (fun h => isWeight π (bestBehavior M π G) 0 h * G h) = 0 := by
  rw [(isMinOn_secondMoment_bestBehavior M hM π s₀ G).2.2.2.2.2.2]
  have hE : expectation (fun h => (law M hM π s₀ 0 h).toReal) G = G s₀ := by
    change ∑ x : History S A 0, (law M hM π s₀ 0 x).toReal * G x = G s₀
    refine (Fintype.sum_eq_single (s₀ : History S A 0) fun x hx => ?_).trans ?_
    · rw [law_toReal_apply]
      simp [weight, factors, History.origin, hx]
    · rw [law_toReal_apply]
      simp [weight, factors, History.origin]
  rw [hE, show momentToGo M π G 0 0 s₀ = G s₀ ^ 2 from dite_eq_left rfl, sub_self]

end CSLibExtTest.Algorithms.Lean.MDP.BestBehavior
