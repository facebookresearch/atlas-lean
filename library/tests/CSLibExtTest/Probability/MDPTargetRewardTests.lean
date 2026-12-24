/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.MDPTargetReward
import Cslib.Probability.PMF
import Mathlib.Tactic.NormNum

namespace Cslib.Algorithms.Lean.MarkovDecision.Tests

open scoped BigOperators ENNReal

private def target : Set Bool := {true}

private theorem target_nonempty : target.Nonempty := ⟨true, rfl⟩

@[simp] private theorem mem_target (s : Bool) : s ∈ target ↔ s = true := Iff.rfl

-- Action `true` hits the target from either state. At `false`, action `false`
-- is either disabled or a self-loop. The target has infinite reward.
private noncomputable def row (allowLoop s a : Bool) : Bool → ℝ≥0∞ :=
  if s || a then ⇑(PMF.pure true) else if allowLoop then ⇑(PMF.pure false) else 0

private noncomputable def twoState (allowLoop : Bool) (r : ℝ≥0∞) : StateRewardMDP Bool Bool where
  prob := row allowLoop
  reward := fun s _ => if s then ∞ else r
  initialState := false
  reward_independent := fun _ _ _ => rfl
  prob_zero_or_pmf := by
    intro s a
    unfold row
    split
    · exact Or.inr ⟨_, rfl⟩
    · split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
  exists_enabled := fun s => ⟨true, PMF.pure true, by simp [row]⟩

private noncomputable def hitNow (allowLoop : Bool) (r : ℝ≥0∞) :
    (twoState allowLoop r).Scheduler :=
  fun _ _ => ⟨true, PMF.pure true, by simp [twoState, row]⟩

private noncomputable def loop (r : ℝ≥0∞) : (twoState true r).Scheduler :=
  fun n h => ⟨false, PMF.pure (h (Fin.last n)), by cases h (Fin.last n) <;> rfl⟩

private def atTarget : FirstHitPath true target where
  length := 0
  states := fun _ => true
  start_eq := rfl
  last_mem := rfl
  before_notMem := Fin.elim0

private def oneStep : FirstHitPath false target where
  length := 1
  states := ![false, true]
  start_eq := rfl
  last_mem := rfl
  before_notMem := by
    intro i
    rw [Subsingleton.elim i 0]
    simp [mem_target]

private theorem eq_atTarget (p : FirstHitPath true target) : p = atTarget := by
  obtain ⟨n, states, start, _, before⟩ := p
  cases n with
  | zero =>
    have hs : states = fun _ => true := by
      funext i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      exact start
    subst states
    rfl
  | succ n => exact (before 0 (by simpa using start)).elim

private theorem eq_oneStep_of_length (p : FirstHitPath false target) (hp : p.length = 1) :
    p = oneStep := by
  obtain ⟨n, states, start, last, _⟩ := p
  change n = 1 at hp
  subst n
  have hs : states = ![false, true] := by
    funext i
    refine Fin.cases start (fun j => ?_) i
    rw [Subsingleton.elim j 0]
    exact (mem_target _).mp last
  subst states
  rfl

private theorem first_action_eq_true {r : ℝ≥0∞} (σ : (twoState false r).Scheduler)
    {n : ℕ} (h : Fin (n + 1) → Bool) (hh : h (Fin.last n) = false) : (σ n h).val = true := by
  cases ha : (σ n h).val with
  | true => rfl
  | false =>
    obtain ⟨μ, hμ⟩ := (σ n h).property
    have hzero : (0 : Bool → ℝ≥0∞) = ⇑μ := by
      simpa [twoState, row, hh, ha] using hμ
    have hsum := congrArg (fun f : Bool → ℝ≥0∞ => ∑' s, f s) hzero
    change (∑' _ : Bool, (0 : ℝ≥0∞)) = ∑' s, μ s at hsum
    rw [PMF.tsum_coe] at hsum
    simp at hsum

private theorem oneStep_weight {r : ℝ≥0∞} (σ : (twoState false r).Scheduler) :
    oneStep.weight (twoState false r) σ = 1 := by
  rw [FirstHitPath.weight, Finset.prod_congr rfl (g := fun _ => 1)]
  · simp
  · intro i _
    change Fin 1 at i
    rw [Subsingleton.elim i 0]
    let h := Fin.take 1 (by decide) oneStep.states
    change (twoState false r).prob false (σ 0 h).val true = 1
    rw [first_action_eq_true σ h rfl]
    exact PMF.pure_apply_self true

private theorem oneStep_reward (allowLoop : Bool) (r : ℝ≥0∞) :
    oneStep.reward (twoState allowLoop r) = r := by
  rw [oneStep.reward_eq_sum_of_step_rewards _ false (r := fun _ => r)]
  · exact Fin.sum_univ_one _
  · intro i
    change Fin 1 at i
    rw [Subsingleton.elim i 0]
    rfl

-- All other first-hit sequences either cannot have length zero or start with a
-- transition from `false` to `false`, which has probability zero in this model.
private theorem weight_eq_zero_of_ne_oneStep {r : ℝ≥0∞} (σ : (twoState false r).Scheduler)
    (p : FirstHitPath false target) (hp : p ≠ oneStep) : p.weight (twoState false r) σ = 0 := by
  obtain ⟨n, states, start, last, before⟩ := p
  cases n with
  | zero => exact (Bool.false_ne_true (start.symm.trans ((mem_target _).mp last))).elim
  | succ n =>
    cases n with
    | zero => exact (hp (eq_oneStep_of_length _ rfl)).elim
    | succ n =>
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 2))) ?_
      have hs : states (0 : Fin (n + 2)).succ = false := by
        have h := before (1 : Fin (n + 2))
        cases ht : states (0 : Fin (n + 2)).succ with
        | false => rfl
        | true => exact (h (show states (1 : Fin (n + 2)).castSucc ∈ target from ht)).elim
      have ha := first_action_eq_true σ (Fin.take 1 (by omega) states) start
      change (twoState false r).prob (states 0) _ (states (0 : Fin (n + 2)).succ) = 0
      rw [hs]
      simp [twoState, row, ha, start, PMF.pure_apply]

-- A zero-step first hit collects no reward, even at a state with infinite reward.
private theorem at_target_sums (σ : (twoState false 3).Scheduler) :
    (∑' p : FirstHitPath true target, p.weight (twoState false 3) σ) = 1 ∧
      (∑' p : FirstHitPath true target, p.weight (twoState false 3) σ *
        p.reward (twoState false 3)) = 0 := by
  constructor
  · rw [tsum_eq_single atTarget (fun p hp => (hp (eq_atTarget p)).elim),
      FirstHitPath.weight, Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    · intro i _
      exact Fin.elim0 i
  · exact tsum_eq_zero_iff.mpr fun p => by
      rw [eq_atTarget p, atTarget.reward_eq_sum_of_step_rewards _ false
        (r := fun _ => 0) (fun i => Fin.elim0 i), Finset.sum_const_zero, mul_zero]

-- Compute the first-hit weight sum and the weighted reward without the expectation definition.
private theorem immediate_sums (σ : (twoState false 3).Scheduler) :
    (∑' p : FirstHitPath false target, p.weight (twoState false 3) σ) = 1 ∧
      (∑' p : FirstHitPath false target, p.weight (twoState false 3) σ *
        p.reward (twoState false 3)) = 3 := by
  constructor
  · rw [tsum_eq_single oneStep (weight_eq_zero_of_ne_oneStep σ), oneStep_weight]
  · rw [tsum_eq_single oneStep (fun p hp => by rw [weight_eq_zero_of_ne_oneStep σ p hp, zero_mul]),
      oneStep_weight, oneStep_reward, one_mul]

-- The looping scheduler has no positive-weight first-hit path: its last
-- transition would have to go from `false` to `true` under the self-loop action.
private theorem loop_weight_zero (r : ℝ≥0∞) (p : FirstHitPath false target) :
    p.weight (twoState true r) (loop r) = 0 := by
  obtain ⟨n, states, start, last, before⟩ := p
  cases n with
  | zero => exact (Bool.false_ne_true (start.symm.trans ((mem_target _).mp last))).elim
  | succ n =>
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) ?_
    have hs : states (Fin.last n).castSucc = false := by
      cases ht : states (Fin.last n).castSucc with
      | false => rfl
      | true => exact (before (Fin.last n) ht).elim
    simp [twoState, row, loop, hs, (mem_target _).mp last, PMF.pure_apply]

example : (∑' p : FirstHitPath false target, p.weight (twoState true 3) (loop 3)) = 0 :=
  tsum_eq_zero_iff.mpr (loop_weight_zero 3)

example : oneStep.weight (twoState true 3) (hitNow true 3) = 1 := by
  rw [FirstHitPath.weight, Finset.prod_congr rfl (g := fun _ => 1)]
  · simp
  · intro i _
    change Fin 1 at i
    rw [Subsingleton.elim i 0]
    exact PMF.pure_apply_self true

-- An impossible path does not contribute, even though its cumulative reward is infinite.
example : oneStep.reward (twoState true ∞) = ∞ ∧
    oneStep.weight (twoState true ∞) (loop ∞) * oneStep.reward (twoState true ∞) = 0 := by
  rw [oneStep_reward, loop_weight_zero, zero_mul]
  exact ⟨rfl, rfl⟩

-- Clients: the all-schedulers guard succeeds for the forced hit, and fails
-- when a self-loop is also available, even though another scheduler can hit.
example : (twoState false 3).expectedTargetReward false target target_nonempty = 3 := by
  let : Nonempty (twoState false 3).Scheduler := ⟨hitNow false 3⟩
  rw [StateRewardMDP.expectedTargetReward_eq_iSup_of_iInf_eq_one]
  · simp [fun σ => (immediate_sums σ).2]
  · simp [fun σ => (immediate_sums σ).1]

example : (twoState false 3).expectedTargetReward true target target_nonempty = 0 := by
  let : Nonempty (twoState false 3).Scheduler := ⟨hitNow false 3⟩
  rw [StateRewardMDP.expectedTargetReward_eq_iSup_of_iInf_eq_one]
  · simp [fun σ => (at_target_sums σ).2]
  · simp [fun σ => (at_target_sums σ).1]

example : (twoState true 3).expectedTargetReward false target target_nonempty = ∞ := by
  have hsum : (∑' p : FirstHitPath false target, p.weight (twoState true 3) (loop 3)) = 0 :=
    tsum_eq_zero_iff.mpr (loop_weight_zero 3)
  have hmin : (⨅ σ : (twoState true 3).Scheduler,
      ∑' p : FirstHitPath false target, p.weight (twoState true 3) σ) = 0 :=
    le_antisymm (hsum ▸ iInf_le _ (loop 3)) bot_le
  apply StateRewardMDP.expectedTargetReward_eq_top_of_iInf_ne_one
  simp [hmin]

-- A fair branch from `none` either hits immediately or goes through `some false`.
-- At `some false`, only action `true` goes to the target.
private noncomputable def forkRow (s : Option Bool) (a : Bool) : PMF (Option Bool) :=
  match s with
  | none => (Cslib.Probability.PMF.uniformOfFintype Bool).map some
  | some b => PMF.pure (some (b || a))

private noncomputable def fork : StateRewardMDP (Option Bool) Bool where
  prob s a := ⇑(forkRow s a)
  reward s _ := match s with
    | none => 2
    | some false => 4
    | some true => ∞
  initialState := none
  reward_independent := fun _ _ _ => rfl
  prob_zero_or_pmf := fun s a => Or.inr ⟨forkRow s a, rfl⟩
  exists_enabled := fun s => ⟨true, forkRow s true, rfl⟩

private noncomputable def takeDetour (rememberOrigin : Bool) : fork.Scheduler :=
  fun n h =>
    let a := rememberOrigin && (h 0).isNone && (n == 1)
    ⟨a, forkRow (h (Fin.last n)) a, rfl⟩

private def detour : FirstHitPath (none : Option Bool) ({some true} : Set (Option Bool)) where
  length := 2
  states := ![none, some false, some true]
  start_eq := rfl
  last_mem := rfl
  before_notMem := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [Subsingleton.elim j 0]
      simp

-- The first factor is one half. At the second step the scheduler uses the
-- *initial* observation (`none`); without that choice the same path has weight zero.
private theorem detour_weight (rememberOrigin : Bool) :
    detour.weight fork (takeDetour rememberOrigin) = if rememberOrigin then (2 : ℝ≥0∞)⁻¹ else 0 := by
  have h : forkRow none false (some false) = (2 : ℝ≥0∞)⁻¹ := by
    rw [forkRow, PMF.map_apply, tsum_eq_single false]
    · simp [Fintype.card_bool]
    · intro b hb
      cases b <;> simp_all
  have hprod : detour.weight fork (takeDetour rememberOrigin) =
      ∏ i : Fin 2, ![(2 : ℝ≥0∞)⁻¹, if rememberOrigin then 1 else 0] i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change Fin 2 at i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h
    · rw [Subsingleton.elim j 0]
      change forkRow (some false) (rememberOrigin && true && true) (some true) =
        if rememberOrigin then 1 else 0
      cases rememberOrigin <;> simp [forkRow, PMF.pure_apply]
  rw [hprod, Fin.prod_univ_two]
  cases rememberOrigin <;> simp

example : detour.weight fork (takeDetour true) = (2 : ℝ≥0∞)⁻¹ := detour_weight true

example : detour.weight fork (takeDetour false) = 0 := detour_weight false

private theorem detour_reward_of {M : StateRewardMDP (Option Bool) Bool}
    (h₀ : M.reward none false = 2) (h₁ : M.reward (some false) false = 4) :
    detour.reward M = 6 := by
  rw [detour.reward_eq_sum_of_step_rewards M false (r := ![2, 4])]
  · change (∑ i : Fin 2, _) = 6
    rw [Fin.sum_univ_two]
    change (2 : ℝ≥0∞) + 4 = 6
    norm_num
  · intro i
    change Fin 2 at i
    refine Fin.cases h₀ (fun j => ?_) i
    rw [Subsingleton.elim j 0]
    exact h₁

example : detour.reward fork = 6 := detour_reward_of rfl rfl

-- A deterministic choice: action `false` goes straight to the target;
-- action `true` at the start visits one extra rewarding state before the target.
private def branchNext (s : Option Bool) (a : Bool) : Option Bool :=
  if s.isNone && a then some false else some true

private noncomputable def choice : StateRewardMDP (Option Bool) Bool where
  prob s a := ⇑(PMF.pure (branchNext s a))
  reward := fork.reward
  initialState := none
  reward_independent := fork.reward_independent
  prob_zero_or_pmf := fun s a => Or.inr ⟨PMF.pure (branchNext s a), rfl⟩
  exists_enabled := fun s => ⟨false, PMF.pure (branchNext s false), rfl⟩

private def chooseAction (a : Bool) : choice.Scheduler :=
  fun n h => ⟨a, PMF.pure (branchNext (h (Fin.last n)) a), rfl⟩

private def direct : FirstHitPath (none : Option Bool) ({some true} : Set (Option Bool)) where
  length := 1
  states := ![none, some true]
  start_eq := rfl
  last_mem := rfl
  before_notMem := by
    intro i
    rw [Subsingleton.elim i 0]
    simp

private def route (a : Bool) : FirstHitPath (none : Option Bool) ({some true} : Set (Option Bool)) :=
  if a then detour else direct

private def initialHistory : Fin 1 → Option Bool := fun _ => none

private theorem initial_prefix {n : ℕ} (states : Fin (n + 1) → Option Bool)
    (h₀ : states 0 = none) : Fin.take 1 (by omega) states = initialHistory := by
  funext i
  rw [Subsingleton.elim i 0]
  exact h₀

private theorem choice_path_step (σ : choice.Scheduler)
    (p : FirstHitPath (none : Option Bool) ({some true} : Set (Option Bool)))
    (hp : p.weight choice σ ≠ 0) (i : Fin p.length) :
    p.states i.succ = branchNext (p.states i.castSucc)
      (σ i.val (Fin.take (i.val + 1) (Nat.succ_le_succ i.isLt.le) p.states)).val := by
  by_contra h
  apply hp
  exact Finset.prod_eq_zero (Finset.mem_univ i) (PMF.pure_apply_of_ne _ _ h)

-- For an arbitrary scheduler, each nonzero-weight path is the route selected by
-- its first action. After the first transition, action choices are irrelevant.
private theorem eq_route_of_weight_ne_zero (σ : choice.Scheduler)
    (p : FirstHitPath (none : Option Bool) ({some true} : Set (Option Bool)))
    (hp : p.weight choice σ ≠ 0) : p = route (σ 0 initialHistory).val := by
  obtain ⟨n, states, start, last, before⟩ := p
  cases n with
  | zero => simp [start] at last
  | succ n =>
    have h₁ := choice_path_step σ ⟨n + 1, states, start, last, before⟩ hp 0
    change states (Fin.succ (0 : Fin (n + 1))) =
      branchNext (states 0) (σ 0 (Fin.take 1 (by omega) states)).val at h₁
    rw [initial_prefix states start, start] at h₁
    cases ha : (σ 0 initialHistory).val with
    | false =>
      have ht : states (Fin.succ (0 : Fin (n + 1))) = some true := by
        simpa [branchNext, ha] using h₁
      cases n with
      | zero =>
        have hs : states = direct.states := by
          funext i
          refine Fin.cases start (fun j => ?_) i
          rw [Subsingleton.elim j 0]
          exact ht
        subst states
        rfl
      | succ n => exact (before 1 (show states (Fin.succ (0 : Fin (n + 2))) ∈ _ from ht)).elim
    | true =>
      have hm : states (Fin.succ (0 : Fin (n + 1))) = some false := by
        simpa [branchNext, ha] using h₁
      cases n with
      | zero =>
        change states (Fin.succ (0 : Fin 1)) = some true at last
        rw [hm] at last
        cases last
      | succ n =>
        have h₂ := choice_path_step σ ⟨n + 2, states, start, last, before⟩ hp 1
        change states (Fin.succ (1 : Fin (n + 2))) =
          branchNext (states (Fin.succ (0 : Fin (n + 2)))) _ at h₂
        rw [hm] at h₂
        have ht : states (Fin.succ (1 : Fin (n + 2))) = some true := by
          simpa [branchNext] using h₂
        cases n with
        | zero =>
          have hs : states = detour.states := by
            funext i
            refine Fin.cases start (fun j => ?_) i
            refine Fin.cases hm (fun k => ?_) j
            rw [Subsingleton.elim k 0]
            exact ht
          subst states
          rfl
        | succ n => exact (before 2 (show states (Fin.succ (1 : Fin (n + 3))) ∈ _ from ht)).elim

private theorem route_weight (σ : choice.Scheduler) :
    (route (σ 0 initialHistory).val).weight choice σ = 1 := by
  cases ha : (σ 0 initialHistory).val with
  | false =>
    change direct.weight choice σ = 1
    rw [FirstHitPath.weight, Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    · intro i _
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      change PMF.pure (branchNext none (σ 0 (Fin.take 1 (by decide) direct.states)).val)
        (some true) = 1
      rw [initial_prefix direct.states rfl, ha]
      exact PMF.pure_apply_self _
  | true =>
    change detour.weight choice σ = 1
    rw [FirstHitPath.weight, Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    · intro i _
      change Fin 2 at i
      refine Fin.cases ?_ (fun j => ?_) i
      · change PMF.pure (branchNext none (σ 0 (Fin.take 1 (by decide) detour.states)).val)
          (some false) = 1
        rw [initial_prefix detour.states rfl, ha]
        exact PMF.pure_apply_self _
      · rw [Subsingleton.elim j 0]
        change PMF.pure (branchNext (some false) _) (some true) = 1
        exact PMF.pure_apply_self _

private theorem route_reward (a : Bool) : (route a).reward choice = if a then 6 else 2 := by
  cases a with
  | false =>
    change direct.reward choice = 2
    rw [direct.reward_eq_sum_of_step_rewards _ false (r := fun _ => 2)]
    · exact Fin.sum_univ_one _
    · intro i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      rfl
  | true => exact detour_reward_of rfl rfl

-- Compute both sums for every scheduler, independently of expectedTargetReward.
private theorem choice_sums (σ : choice.Scheduler) :
    (∑' p : FirstHitPath none ({some true} : Set (Option Bool)), p.weight choice σ) = 1 ∧
      (∑' p : FirstHitPath none ({some true} : Set (Option Bool)),
        p.weight choice σ * p.reward choice) = if (σ 0 initialHistory).val then 6 else 2 := by
  classical
  let p₀ := route (σ 0 initialHistory).val
  have hz (p : FirstHitPath none ({some true} : Set (Option Bool))) (hp : p ≠ p₀) :
      p.weight choice σ = 0 := by
    by_contra h
    exact hp (eq_route_of_weight_ne_zero σ p h)
  constructor
  · rw [tsum_eq_single p₀ hz, route_weight]
  · rw [tsum_eq_single p₀ (fun p hp => by rw [hz p hp, zero_mul]), route_weight, one_mul, route_reward]

private theorem choiceTarget_nonempty : ({some true} : Set (Option Bool)).Nonempty :=
  ⟨some true, by simp⟩

-- Every scheduler hits with probability one; the two constant-action schedulers
-- have rewards 2 and 6. The definition must choose the larger, not the smaller.
example : choice.expectedTargetReward none {some true} choiceTarget_nonempty = 6 := by
  let : Nonempty choice.Scheduler := ⟨chooseAction false⟩
  rw [StateRewardMDP.expectedTargetReward_eq_iSup_of_iInf_eq_one]
  · simp only [fun σ => (choice_sums σ).2]
    apply le_antisymm
    · exact iSup_le fun σ => by split <;> norm_num
    · exact le_iSup_of_le (chooseAction true) le_rfl
  · simp [fun σ => (choice_sums σ).1]

end Cslib.Algorithms.Lean.MarkovDecision.Tests
