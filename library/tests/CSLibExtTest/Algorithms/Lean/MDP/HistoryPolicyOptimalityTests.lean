/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyOptimality
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.NormNum

/-!
# Tests for the optimality of deterministic stationary policies among history-dependent policies

The truncated-horizon bound and the upper bound for a history-dependent randomized policy,
attainment by every greedy deterministic stationary policy (including both actions of a tie), the
pointwise supremum over all history-dependent randomized policies, the randomized example, and two
negative controls: attainment needs the greedy hypothesis, and the greatest value needs every
action to be available.
-/

set_option autoImplicit false

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- One state; action `true` pays `1`, action `false` pays `0`. -/
private def toy : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

private theorem toy_stochastic : toy.Stochastic := by
  constructor
  · intro s a s'
    simp [toy]
  · intro s a
    simp [toy]

-- The state never changes, but the policy copies the previous action after a fair first draw.
private noncomputable def copyPolicy :
    HistoryPolicy (fun _ : Unit => Set.univ : Unit → Set Bool) where
  actionLaw
    | 0, _ => PMF.uniformFintype Bool
    | _ + 1, h => PMF.pure h.2.1
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- One state; both actions pay `1`. -/
private def tie : MDP Unit Bool ℝ where
  reward _ _ := 1
  prob _ _ _ := 1

private theorem tie_stochastic : tie.Stochastic := by
  constructor
  · intro s a s'
    simp [tie]
  · intro s a
    simp [tie]

/-- The optimal value of `toy` at discount `1 / 2` is `2`: the constant `2` is a fixed point of the
Bellman optimality operator, since `max (1 + 2 / 2) (0 + 2 / 2) = 2`. Intended proof:
`eq_optimalValue_of_bellman_eq`. -/
theorem toy_optimalValue :
    optimalValue toy (1 / 2) toy_stochastic (by norm_num) (by norm_num) = fun _ => 2 := by
  have h : bellman toy (1 / 2) (fun _ => 2) = fun _ => 2 := by
    funext s
    change Finset.univ.sup' Finset.univ_nonempty (qValue toy (1 / 2) (fun _ => 2) s) = 2
    apply le_antisymm
    · apply Finset.sup'_le
      intro a _
      cases a
      · simp only [qValue, toy, Fintype.sum_unique]
        norm_num
      · simp only [qValue, toy, Fintype.sum_unique]
        norm_num
    · have hq : qValue toy (1 / 2) (fun _ => 2) s true = 2 := by
        simp only [qValue, toy, Fintype.sum_unique]
        norm_num
      have hle : qValue toy (1 / 2) (fun _ => 2) s true ≤
          Finset.univ.sup' Finset.univ_nonempty (qValue toy (1 / 2) (fun _ => 2) s) :=
        Finset.le_sup' _ (Finset.mem_univ true)
      rw [hq] at hle
      exact hle
  exact (eq_optimalValue_of_bellman_eq toy_stochastic _ _ h).symm

/-- The upper bound applies to a genuinely history-dependent randomized policy: `copyPolicy`
draws its first action fairly and then repeats it, so its value is `1`. Intended proof:
`HistoryPolicy.discountedValue_le_optimalValue` and `toy_optimalValue`. -/
theorem tH1_copyPolicy_le :
    HistoryPolicy.discountedValue toy toy_stochastic copyPolicy () (1 / 2) ≤ 2 := by
  have hle := HistoryPolicy.discountedValue_le_optimalValue (M := toy) (hM := toy_stochastic)
    (π := copyPolicy) (s₀ := ()) (γ := 1 / 2) (by norm_num) (by norm_num)
  have heq := congrFun toy_optimalValue ()
  exact LE.le.trans hle (Eq.le heq)

/-- The truncated-horizon bound at horizon `2` with terminal value `0`: two steps of value
iteration from `0` on `toy` give `1` and then `3 / 2`, while the two discounted expected rewards
of `copyPolicy` sum to `3 / 4`. Intended proof:
`HistoryPolicy.sum_range_discountedReward_add_le_valueIteration` at `W = 0`. -/
theorem tH2_truncated_two :
    ∑ t ∈ Finset.range 2, (1 / 2 : ℝ) ^ t *
        HistoryPolicy.expectedReward toy toy_stochastic copyPolicy () t ≤ 3 / 2 := by
  have h := HistoryPolicy.sum_range_discountedReward_add_le_valueIteration (M := toy)
    (hM := toy_stochastic) (π := copyPolicy) (s₀ := ()) (γ := 1 / 2) (by norm_num) 2 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
  have hvi : valueIteration toy (1 / 2) 2 0 () ≤ 3 / 2 := by
    change bellman toy (1 / 2) (bellman toy (1 / 2) 0) () ≤ 3 / 2
    have hinner : ∀ s, bellman toy (1 / 2) 0 s ≤ 1 := by
      intro s
      change Finset.univ.sup' Finset.univ_nonempty (qValue toy (1 / 2) 0 s) ≤ 1
      apply Finset.sup'_le
      intro a _
      cases a
      · simp only [qValue, toy, Pi.zero_apply, Fintype.sum_unique]
        norm_num
      · simp only [qValue, toy, Pi.zero_apply, Fintype.sum_unique]
        norm_num
    change Finset.univ.sup' Finset.univ_nonempty
      (qValue toy (1 / 2) (bellman toy (1 / 2) 0) ()) ≤ 3 / 2
    apply Finset.sup'_le
    intro a _
    cases a
    · simp only [qValue]
      rw [Finset.sum_eq_single () (fun b _ hb => absurd (Subsingleton.elim b ()) hb)
        (fun h => absurd (Finset.mem_univ ()) h)]
      have hr : toy.reward () false = 0 := by norm_num [toy]
      have hp : toy.prob () false () = 1 := by norm_num [toy]
      rw [hr, hp]
      have h1 := hinner ()
      linarith
    · simp only [qValue]
      rw [Finset.sum_eq_single () (fun b _ hb => absurd (Subsingleton.elim b ()) hb)
        (fun h => absurd (Finset.mem_univ ()) h)]
      have hr : toy.reward () true = 1 := by norm_num [toy]
      have hp : toy.prob () true () = 1 := by norm_num [toy]
      rw [hr, hp]
      have h1 := hinner ()
      linarith
  exact LE.le.trans h hvi

/-- The two-state nonzero-terminal control for the truncated-horizon bound: zero rewards, a
deterministic move from state `0` to state `1`, terminal values `W 0 = 0` and `W 1 = 4`, discount
`1 / 2` and horizon `1`. The discounted terminal contribution and the one-step Bellman iterate from
state `0` both equal `2`; omitting the terminal payoff, discounting it differently or evaluating it
at the initial state instead of the last state of the history would change that value. Intended
proof: the bound `HistoryPolicy.sum_range_discountedReward_add_le_valueIteration` at `N = 1` with
this `W`, plus the one-step law and Bellman computations. -/
theorem tH2_terminal_two_state :
    ∃ (M : MDP (Fin 2) Unit ℝ) (hM : M.Stochastic)
      (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit))) (W : Fin 2 → ℝ),
      (∀ s a, M.reward s a = 0) ∧ (∀ a s', M.prob 0 a s' = if s' = 1 then 1 else 0) ∧
      W 0 = 0 ∧ W 1 = 4 ∧
      ∑ t ∈ Finset.range 1, (1 / 2 : ℝ) ^ t * HistoryPolicy.expectedReward M hM π 0 t +
          (1 / 2 : ℝ) ^ 1 * ∑ x : History (Fin 2) Unit 1,
            (HistoryPolicy.law M hM π 0 1 x).toReal * W (History.last 1 x) = 2 ∧
      valueIteration M (1 / 2) 1 W 0 = 2 ∧
      ∑ t ∈ Finset.range 1, (1 / 2 : ℝ) ^ t * HistoryPolicy.expectedReward M hM π 0 t +
          (1 / 2 : ℝ) ^ 1 * ∑ x : History (Fin 2) Unit 1,
            (HistoryPolicy.law M hM π 0 1 x).toReal * W (History.last 1 x) ≤
        valueIteration M (1 / 2) 1 W 0 := by
  let MW : MDP (Fin 2) Unit ℝ :=
    { reward := fun _ _ => 0, prob := fun _ _ s' => if s' = 1 then 1 else 0 }
  have hprob : ∀ (s : Fin 2) (a : Unit) (s' : Fin 2),
      MW.prob s a s' = (if s' = 1 then (1 : ℝ) else 0) := fun _ _ _ => rfl
  have hrew : ∀ (s : Fin 2) (a : Unit), MW.reward s a = 0 := fun _ _ => rfl
  have hMW : MW.Stochastic := by
    constructor
    · intro s a s'
      simp only [hprob]
      split_ifs <;> norm_num
    · intro s a
      simp only [hprob]
      rw [Fintype.sum_ite_eq']
  let πW : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit)) :=
    HistoryPolicy.ofStationary fun _ : Fin 2 => ()
  let WW : Fin 2 → ℝ := fun s => if s = 1 then 4 else 0
  have hW0 : WW 0 = 0 := rfl
  have hW1 : WW 1 = 4 := rfl
  have hγ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hexp0 : HistoryPolicy.expectedReward MW hMW πW 0 0 = 0 := by
    simp only [HistoryPolicy.expectedReward, hrew, mul_zero, Finset.sum_const_zero]
  have hstate : ∀ (x : History (Fin 2) Unit 0) (a : Unit),
      (∑ s, MW.prob (History.last 0 x) a s * WW s) = 4 := by
    intro x a
    simp only [hprob, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', hW1]
  have hact : ∀ x : History (Fin 2) Unit 0,
      (∑ a, (πW.actionLaw 0 x a).toReal *
        ∑ s, MW.prob (History.last 0 x) a s * WW s) = 4 := by
    intro x
    have hmass : (∑ a, (πW.actionLaw 0 x a).toReal) = 1 :=
      (isRowStochastic_ofPMF fun _ : Unit => πW.actionLaw 0 x).2 ()
    simp only [hstate, ← Finset.sum_mul, hmass, one_mul]
  have hterm0 : ∀ x : History (Fin 2) Unit 0,
      (HistoryPolicy.law MW hMW πW 0 0 x).toReal * 4 =
        (if x = 0 then (4 : ℝ) else 0) := by
    intro x
    rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
      History.origin, List.prod_nil, mul_one, ite_mul, one_mul, zero_mul]
  have htermval : (∑ x : History (Fin 2) Unit 1,
      (HistoryPolicy.law MW hMW πW 0 1 x).toReal * WW (History.last 1 x)) = 4 := by
    have hval : (∑ p : History (Fin 2) Unit 0 × (Unit × Fin 2),
        (HistoryPolicy.law MW hMW πW 0 (0 + 1) p).toReal * WW p.2.2) = 4 := by
      have h_law :=
        HistoryPolicy.sum_law_succ_mul MW hMW πW 0 0 (fun _ _ s => WW s)
      rw [h_law]
      simp only [hact, hterm0, Fintype.sum_ite_eq']
    exact hval
  have htrunc : (∑ t ∈ Finset.range 1, (1 / 2 : ℝ) ^ t *
        HistoryPolicy.expectedReward MW hMW πW 0 t +
        (1 / 2 : ℝ) ^ 1 * ∑ x : History (Fin 2) Unit 1,
          (HistoryPolicy.law MW hMW πW 0 1 x).toReal * WW (History.last 1 x)) = 2 := by
    rw [Finset.sum_range_one, pow_zero, hexp0, htermval]
    norm_num
  have hvi : valueIteration MW (1 / 2) 1 WW 0 = 2 := by
    simp only [valueIteration, Function.iterate_one, bellman]
    apply le_antisymm
    · apply Finset.sup'_le
      intro a _
      simp only [qValue, hrew, hprob, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', hW1]
      norm_num
    · have hq : qValue MW (1 / 2) WW 0 () = 2 := by
        simp only [qValue, hrew, hprob, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', hW1]
        norm_num
      have hle : qValue MW (1 / 2) WW 0 () ≤
          Finset.univ.sup' Finset.univ_nonempty (qValue MW (1 / 2) WW 0) :=
        Finset.le_sup' _ (Finset.mem_univ ())
      rw [hq] at hle
      exact hle
  refine ⟨MW, hMW, πW, WW, hrew, hprob 0, hW0, hW1, htrunc, hvi, ?_⟩
  exact HistoryPolicy.sum_range_discountedReward_add_le_valueIteration MW hMW πW 0 hγ 1 WW

/-- Attainment by every greedy policy, not only by `greedy`: in `tie` both actions maximize the
action value, and each of the two deterministic stationary policies attains the optimal value.
Intended proof: `HistoryPolicy.discountedValue_ofStationary_eq_optimalValue`. -/
theorem tH3_tie_attains : ∀ b : Bool,
    HistoryPolicy.discountedValue tie tie_stochastic (HistoryPolicy.ofStationary fun _ => b) ()
        (1 / 2) =
      optimalValue tie (1 / 2) tie_stochastic (by norm_num) (by norm_num) () := by
  intro b
  refine HistoryPolicy.discountedValue_ofStationary_eq_optimalValue (M := tie)
    (hM := tie_stochastic) (s₀ := ()) (γ := 1 / 2) (by norm_num) (by norm_num) ?_
  intro s a
  apply le_of_eq
  simp only [qValue, tie]

/-- The greedy policy for the optimal value of `toy` attains it: its value is `2`. Intended proof:
`HistoryPolicy.discountedValue_ofStationary_greedy` and `toy_optimalValue`. -/
theorem tH4_greedy_toy :
    HistoryPolicy.discountedValue toy toy_stochastic (HistoryPolicy.ofStationary (greedy toy
        (1 / 2) (optimalValue toy (1 / 2) toy_stochastic (by norm_num) (by norm_num)))) ()
        (1 / 2) = 2 := by
  have h := HistoryPolicy.discountedValue_ofStationary_greedy (M := toy) (hM := toy_stochastic)
    (s₀ := ()) (γ := 1 / 2) (by norm_num) (by norm_num)
  have heq := congrFun toy_optimalValue ()
  exact Eq.trans h heq

/-- The source's pointwise optimal value, the supremum of `V^π(s)` over all policies, at the one
state of `toy`: the values of the history-dependent randomized policies with every action
available have greatest element `2`, which is therefore their supremum. Intended proof:
`HistoryPolicy.isGreatest_discountedValue` at `()` and `toy_optimalValue`. -/
theorem tH5_isGreatest_sSup_toy :
    IsGreatest (Set.range fun π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool)) =>
        HistoryPolicy.discountedValue toy toy_stochastic π () (1 / 2)) 2 ∧
      sSup (Set.range fun π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool)) =>
        HistoryPolicy.discountedValue toy toy_stochastic π () (1 / 2)) = 2 := by
  obtain ⟨hmem, hub⟩ := (HistoryPolicy.isGreatest_discountedValue (M := toy)
    (hM := toy_stochastic) (γ := 1 / 2) (by norm_num) (by norm_num)).1
  obtain ⟨π, hπ⟩ := hmem
  have hG : IsGreatest (Set.range fun π :
      HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool)) =>
      HistoryPolicy.discountedValue toy toy_stochastic π () (1 / 2)) 2 := by
    constructor
    · refine ⟨π, ?_⟩
      exact Eq.trans (congrFun hπ ()) (congrFun toy_optimalValue ())
    · intro x hx
      obtain ⟨π', rfl⟩ := hx
      have hle := mem_upperBounds.mp hub _ (Set.mem_range_self π')
      exact LE.le.trans (Pi.le_def.mp hle ()) (Eq.le (congrFun toy_optimalValue ()))
  exact ⟨hG, IsGreatest.csSup_eq hG⟩

/-- The randomized example as a comparison with a deterministic stationary policy: a policy that
plays each action with probability `1 / 2` after every history has a smaller value than the
deterministic stationary policy playing `true`. Intended proof: the witness of
`HistoryPolicy.exists_randomized_discountedValue_lt_optimalValue`. -/
theorem tH6_randomized_lt_stationary :
    ∃ (M : MDP Unit Bool ℝ) (hM : M.Stochastic)
      (π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool))),
      (∀ t h a, π.actionLaw t h a = 2⁻¹) ∧
        HistoryPolicy.discountedValue M hM π () (1 / 2) <
          HistoryPolicy.discountedValue M hM (HistoryPolicy.ofStationary fun _ => true) ()
            (1 / 2) := by
  obtain ⟨M, hM, π, -, -, hmass, h1, h2, -, -⟩ :=
    HistoryPolicy.exists_randomized_discountedValue_lt_optimalValue
  refine ⟨M, hM, π, hmass, ?_⟩
  rw [h1, h2]
  norm_num

/-- Attainment needs the greedy hypothesis: on `toy`, not every deterministic stationary policy
attains the optimal value, since playing `false` is worth `0` and the optimal value is `2`.
Intended proof: specialize to `fun _ => false`. -/
theorem historyOptimality_needs_greedy :
    ¬ ∀ σ : Unit → Bool,
      HistoryPolicy.discountedValue toy toy_stochastic (HistoryPolicy.ofStationary σ) () (1 / 2) =
        optimalValue toy (1 / 2) toy_stochastic (by norm_num) (by norm_num) () := by
  intro hall
  have hσ := hall fun _ => false
  have hstat := HistoryPolicy.discountedValue_ofStationary (M := toy) (hM := toy_stochastic)
    (s₀ := ()) (γ := 1 / 2) (by norm_num) (by norm_num) (fun _ => false)
  have hbell : policyBellman toy (1 / 2) (fun _ => false) (fun _ => 0) = fun _ => 0 := by
    funext s
    cases s
    simp only [policyBellman, qValue, toy, Fintype.sum_unique]
    norm_num
  have hpol := eq_policyValue_of_policyBellman_eq (M := toy) (γ := 1 / 2) toy_stochastic
    (by norm_num) (by norm_num) (fun _ => false) hbell
  have e1 := Eq.trans hstat (congrFun hpol ()).symm
  have e2 := congrFun toy_optimalValue ()
  have h0 : (0 : ℝ) = 2 := Eq.trans e1.symm (Eq.trans hσ e2)
  norm_num at h0

/-- The greatest value needs every action to be available: on `toy`, every history-dependent
randomized policy that may only play `false` has value `0`, below the optimal value, while the
upper bound still holds for this class. Intended proof: `HistoryPolicy.available_mass` puts no
mass on `true`, so every expected stage reward is `0`. -/
theorem historyOptimality_needs_unrestricted :
    ∀ π : HistoryPolicy (fun _ : Unit => ({false} : Set Bool)),
      HistoryPolicy.discountedValue toy toy_stochastic π () (1 / 2) = 0 ∧
        HistoryPolicy.discountedValue toy toy_stochastic π () (1 / 2) <
          optimalValue toy (1 / 2) toy_stochastic (by norm_num) (by norm_num) () := by
  intro π
  have hexp : ∀ t, HistoryPolicy.expectedReward toy toy_stochastic π () t = 0 := by
    intro t
    have h := HistoryPolicy.sum_law_succ_mul (M := toy) (hM := toy_stochastic) (π := π)
      (s₀ := ()) t (fun x a _ => toy.reward (History.last t x) a)
    have hRHS : (∑ x : History Unit Bool t,
        (HistoryPolicy.law toy toy_stochastic π () t x).toReal *
          ∑ a, (π.actionLaw t x a).toReal *
            ∑ s, toy.prob (History.last t x) a s * toy.reward (History.last t x) a) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have htrue : π.actionLaw t x true = 0 :=
        π.available_mass t x true (by simp only [Set.mem_singleton_iff]; decide)
      have hfalse : toy.reward (History.last t x) false = 0 := by norm_num [toy]
      have hT : (π.actionLaw t x true).toReal * (∑ s,
          toy.prob (History.last t x) true s * toy.reward (History.last t x) true) = 0 := by
        rw [htrue, ENNReal.toReal_zero, zero_mul]
      have hF : (π.actionLaw t x false).toReal * (∑ s,
          toy.prob (History.last t x) false s * toy.reward (History.last t x) false) = 0 := by
        rw [hfalse]
        simp only [mul_zero, Finset.sum_const_zero]
      rw [Fintype.sum_bool, hF, hT, add_zero, mul_zero]
    calc HistoryPolicy.expectedReward toy toy_stochastic π () t
      _ = (∑ x : History Unit Bool t,
            (HistoryPolicy.law toy toy_stochastic π () t x).toReal *
              ∑ a, (π.actionLaw t x a).toReal *
                ∑ s, toy.prob (History.last t x) a s * toy.reward (History.last t x) a) := h
      _ = 0 := hRHS
  have hval : HistoryPolicy.discountedValue toy toy_stochastic π () (1 / 2) = 0 := by
    simp only [HistoryPolicy.discountedValue, hexp, mul_zero]
    exact tsum_zero
  refine ⟨hval, ?_⟩
  have e2 : optimalValue toy (1 / 2) toy_stochastic (by norm_num) (by norm_num) () = 2 :=
    congrFun toy_optimalValue ()
  rw [hval, e2]
  norm_num

#print axioms HistoryPolicy.sum_range_discountedReward_add_le_valueIteration
#print axioms HistoryPolicy.discountedValue_le_optimalValue
#print axioms HistoryPolicy.discountedValue_ofStationary_eq_optimalValue
#print axioms HistoryPolicy.discountedValue_ofStationary_greedy
#print axioms HistoryPolicy.isGreatest_discountedValue
#print axioms HistoryPolicy.exists_randomized_discountedValue_lt_optimalValue

end Cslib.Algorithms.Lean.MarkovDecision
