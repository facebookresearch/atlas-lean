/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AverageRewardExistence
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.Algorithms.Lean.MDP.Diameter
public import CSLibExt.Algorithms.Lean.MDP.AverageReward

/-!
# Tests for average-reward existence

Client checks for `AverageRewardExistence`: a genuine noncommunicating
two-state trap with two absorbing self-loops (rewards `0` and `1`), with
per-policy expected means at positive horizons and per-policy upper gains
`0` from state `0` and `1` from state `1`, statewise suprema `0` and `1`, infinite diameter,
no single-scalar `IsACOE` pair; plus an alternating two-state swap
control of diameter `1` with discounted span `2 / 3` at `γ = 1 / 2`, and
a one-state two-action boundary control at `γ = 0` with value `1`,
greedy action `1`, and diameter `0`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace AverageRewardExistenceTests

/-- **Trap model: two absorbing self-loops.**
States `Fin 2`, one action `Unit`, reward `0` in state `0` and `1` in
state `1`, deterministic self-loop transitions. -/
noncomputable def trapMDP : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 0 then 0 else 1
  prob s _ s' := if s' = s then 1 else 0

/-- **Trap model is stochastic.** -/
theorem trapMDP_stochastic : trapMDP.Stochastic := by
  refine ⟨?_, ?_⟩
  · intro s a s'
    simp only [trapMDP]
    split <;> norm_num
  · intro s a
    simp only [trapMDP]
    fin_cases s <;> simp

/-- **Trap rewards lie in `[0, 1]`.** -/
theorem trapMDP_reward_bounds :
    ∀ s (a : Unit), 0 ≤ trapMDP.reward s a ∧ trapMDP.reward s a ≤ 1 := by
  intro s a
  by_cases hs : s = 0 <;> simp [trapMDP, hs]

/-- **Trap model is not communicating.**
Some ordered pair of distinct states is never reached almost surely under
any stationary deterministic policy. -/
theorem trapMDP_not_communicating : ¬ trapMDP.Communicating trapMDP_stochastic := by
  rw [MDP.communicating_iff]
  push Not
  refine ⟨0, 1, by decide, ?_⟩
  intro π hlim
  have htail : ∀ n : ℕ,
      MDP.hittingTimeTail trapMDP trapMDP_stochastic π 0 1 n = 1 := by
    intro n
    induction n with
    | zero =>
      exact MDP.hittingTimeTail_zero trapMDP trapMDP_stochastic π 0 1
    | succ n ih =>
      rw [MDP.hittingTimeTail_succ trapMDP trapMDP_stochastic π 0 1 n]
      rw [Finset.sum_filter, Fin.sum_univ_two]
      have hprob : trapMDP.prob (0 : Fin 2) (π 0) 0 = 1 := by simp [trapMDP]
      norm_num [trapMDP, hprob] at ih ⊢
      exact ih
  have hfn : MDP.hittingTimeTail trapMDP trapMDP_stochastic π 0 1 =
      (fun _ : ℕ => (1 : ENNReal)) :=
    funext htail
  have hone : Filter.Tendsto (fun _ : ℕ => (1 : ENNReal))
      (Filter.atTop : Filter ℕ) (nhds 0) :=
    hfn ▸ hlim
  have hlim1 : Filter.Tendsto (fun _ : ℕ => (1 : ENNReal))
      (Filter.atTop : Filter ℕ) (nhds 1) :=
    tendsto_const_nhds
  have h10 : (1 : ENNReal) = 0 :=
    tendsto_nhds_unique hlim1 hone
  exact one_ne_zero h10

/-- **Trap diameter is infinite.** -/
theorem trapMDP_diameter_top :
    trapMDP.diameter trapMDP_stochastic = ⊤ := by
  rw [MDP.diameter_eq_top_iff]
  have hnc := trapMDP_not_communicating
  rw [MDP.communicating_iff] at hnc
  push Not at hnc
  exact hnc

/-- **Trap expected means from state 0.**
For every admissible history-dependent policy and every `N > 0`, the
expected `N`-step mean from state `0` is `0`. -/
theorem trapMDP_mean_zero
    (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit))) (N : ℕ) (hN : 0 < N) :
    meanReward trapMDP trapMDP_stochastic π 0 N = 0 := by
  have hvanish : ∀ (t : ℕ) (h : History (Fin 2) Unit t),
      History.last t h ≠ (0 : Fin 2) →
      (HistoryPolicy.law trapMDP trapMDP_stochastic π 0 t h).toReal = 0 := by
    intro t
    induction t with
    | zero =>
      intro h hh
      rw [HistoryPolicy.law_toReal_apply]
      have hh' : h ≠ (0 : Fin 2) := by simpa [History.last] using hh
      simp [HistoryPolicy.weight, HistoryPolicy.factors,
        History.origin, hh']
    | succ t ih =>
      intro h hh
      obtain ⟨h', a, s⟩ := h
      simp only [History.last] at hh
      rw [HistoryPolicy.law_toReal_apply_succ trapMDP trapMDP_stochastic π 0 t h' a s]
      by_cases hlast : History.last t h' ≠ (0 : Fin 2)
      · rw [ih h' hlast]
        ring
      · push Not at hlast
        have hs : s ≠ (0 : Fin 2) := by simpa [hlast] using hh
        have hprob : trapMDP.prob (History.last t h') a s = 0 := by
          simp [trapMDP, hlast, hs]
        rw [hprob]
        ring
  have hexp : ∀ t : ℕ, π.expectedReward trapMDP trapMDP_stochastic 0 t = 0 := by
    intro t
    simp only [HistoryPolicy.expectedReward]
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨h, a, s⟩ := p
    simp only
    by_cases hlast : History.last t h ≠ (0 : Fin 2)
    · have hmass : (HistoryPolicy.law trapMDP trapMDP_stochastic π 0 (t + 1) (h, a, s)).toReal = 0 := by
        rw [HistoryPolicy.law_toReal_apply_succ trapMDP trapMDP_stochastic π 0 t h a s]
        rw [hvanish t h hlast]
        ring
      rw [hmass]
      ring
    · push Not at hlast
      have hrw : trapMDP.reward (History.last t h) a = 0 := by
        rw [hlast]
        simp [trapMDP]
      rw [hrw]
      ring
  simp only [meanReward]
  rw [Finset.sum_congr rfl (fun t _ => hexp t)]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN) : (N : ℝ) ≠ 0)).2
  simp

/-- **Trap expected means from state 1.**
For every admissible history-dependent policy and every `N > 0`, the
expected `N`-step mean from state `1` is `1`. -/
theorem trapMDP_mean_one
    (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit))) (N : ℕ) (hN : 0 < N) :
    meanReward trapMDP trapMDP_stochastic π 1 N = 1 := by
  have hvanish : ∀ (t : ℕ) (h : History (Fin 2) Unit t),
      History.last t h ≠ (1 : Fin 2) →
      (HistoryPolicy.law trapMDP trapMDP_stochastic π 1 t h).toReal = 0 := by
    intro t
    induction t with
    | zero =>
      intro h hh
      rw [HistoryPolicy.law_toReal_apply]
      have hh' : h ≠ (1 : Fin 2) := by simpa [History.last] using hh
      simp [HistoryPolicy.weight, HistoryPolicy.factors,
        History.origin, hh']
    | succ t ih =>
      intro h hh
      obtain ⟨h', a, s⟩ := h
      simp only [History.last] at hh
      rw [HistoryPolicy.law_toReal_apply_succ trapMDP trapMDP_stochastic π 1 t h' a s]
      by_cases hlast : History.last t h' ≠ (1 : Fin 2)
      · rw [ih h' hlast]
        ring
      · push Not at hlast
        have hs : s ≠ (1 : Fin 2) := by simpa [hlast] using hh
        have hprob : trapMDP.prob (History.last t h') a s = 0 := by
          simp [trapMDP, hlast, hs]
        rw [hprob]
        ring
  have htotal : ∀ t : ℕ, ∑ p : History (Fin 2) Unit (t + 1),
      (HistoryPolicy.law trapMDP trapMDP_stochastic π 1 (t + 1) p).toReal = 1 := by
    intro t
    have h := (isRowStochastic_ofPMF
      (fun _ : Unit => HistoryPolicy.law trapMDP trapMDP_stochastic π 1 (t + 1))).2 ()
    change ∑ p : History (Fin 2) Unit (t + 1),
      (HistoryPolicy.law trapMDP trapMDP_stochastic π 1 (t + 1) p).toReal = 1 at h ⊢
    exact h
  have hexp : ∀ t : ℕ, π.expectedReward trapMDP trapMDP_stochastic 1 t = 1 := by
    intro t
    simp only [HistoryPolicy.expectedReward]
    have hcongr : ∀ p : History (Fin 2) Unit t × (Unit × Fin 2),
        (HistoryPolicy.law trapMDP trapMDP_stochastic π 1 (t + 1) p).toReal *
          trapMDP.reward (History.last t p.1) p.2.1 =
        (HistoryPolicy.law trapMDP trapMDP_stochastic π 1 (t + 1) p).toReal := by
      intro p
      obtain ⟨h, a, s⟩ := p
      simp only
      by_cases hlast : History.last t h ≠ (1 : Fin 2)
      · have hmass : (HistoryPolicy.law trapMDP trapMDP_stochastic π 1 (t + 1) (h, a, s)).toReal = 0 := by
          rw [HistoryPolicy.law_toReal_apply_succ trapMDP trapMDP_stochastic π 1 t h a s]
          rw [hvanish t h hlast]
          ring
        rw [hmass]
        ring
      · push Not at hlast
        have hrw : trapMDP.reward (History.last t h) a = 1 := by
          rw [hlast]
          simp [trapMDP]
        rw [hrw]
        ring
    rw [Finset.sum_congr rfl (fun p _ => hcongr p)]
    exact htotal t
  simp only [meanReward]
  rw [Finset.sum_congr rfl (fun t _ => hexp t)]
  simp only [Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul, mul_one]
  have hNe : (N : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hN
  field_simp

/-- **Trap per-policy upper gains from state 0.**
For every admissible history-dependent policy, `upperGain` from state
`0` equals `0`. -/
theorem trapMDP_upperGain_zero
    (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit))) :
    upperGain trapMDP trapMDP_stochastic π 0 = 0 := by
  simp only [upperGain]
  have hev : (fun _ : ℕ => (0 : ℝ)) =ᶠ[Filter.atTop]
      (fun N => meanReward trapMDP trapMDP_stochastic π 0 N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (trapMDP_mean_zero π N (by omega)).symm
  have hlim : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds
  have h2 : Filter.Tendsto (fun N : ℕ => meanReward trapMDP trapMDP_stochastic π 0 N)
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.congr' hev hlim
  exact Filter.Tendsto.limsup_eq h2

/-- **Trap per-policy upper gains from state 1.**
For every admissible history-dependent policy, `upperGain` from state
`1` equals `1`. -/
theorem trapMDP_upperGain_one
    (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit))) :
    upperGain trapMDP trapMDP_stochastic π 1 = 1 := by
  simp only [upperGain]
  have hev : (fun _ : ℕ => (1 : ℝ)) =ᶠ[Filter.atTop]
      (fun N => meanReward trapMDP trapMDP_stochastic π 1 N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (trapMDP_mean_one π N (by omega)).symm
  have hlim : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have h2 : Filter.Tendsto (fun N : ℕ => meanReward trapMDP trapMDP_stochastic π 1 N)
      Filter.atTop (nhds 1) :=
    Filter.Tendsto.congr' hev hlim
  exact Filter.Tendsto.limsup_eq h2

/-- **Trap statewise optimal upper gains.**
The statewise suprema of `upperGain` over all admissible
history-dependent policies are `0` from state `0` and `1` from
state `1`. -/
theorem trapMDP_upper_gains :
    (sSup { g : ℝ | ∃ π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit)),
      g = upperGain trapMDP trapMDP_stochastic π 0 } = 0) ∧
    (sSup { g : ℝ | ∃ π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit)),
      g = upperGain trapMDP trapMDP_stochastic π 1 } = 1) := by
  constructor
  · have hset : { g : ℝ | ∃ π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit)),
        g = upperGain trapMDP trapMDP_stochastic π 0 } = {0} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, rfl⟩
        exact trapMDP_upperGain_zero π
      · intro hg
        rw [hg]
        exact ⟨HistoryPolicy.ofStationary (fun _ : Fin 2 => Unit.unit),
          (trapMDP_upperGain_zero _).symm⟩
    rw [hset]
    simp
  · have hset : { g : ℝ | ∃ π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit)),
        g = upperGain trapMDP trapMDP_stochastic π 1 } = {1} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, rfl⟩
        exact trapMDP_upperGain_one π
      · intro hg
        rw [hg]
        exact ⟨HistoryPolicy.ofStationary (fun _ : Fin 2 => Unit.unit),
          (trapMDP_upperGain_one _).symm⟩
    rw [hset]
    simp

/-- **No single-scalar ACOE pair for the trap.**
There are no `ρ v` with `IsACOE trapMDP ρ v`: the two coordinates force
`ρ = 0` and `ρ = 1`. -/
theorem trapMDP_no_acoe : ¬ ∃ ρ v, IsACOE trapMDP ρ v := by
  rintro ⟨ρ, v, h⟩
  have h0 := h (0 : Fin 2)
  have h1 := h (1 : Fin 2)
  rw [← qValue_greedy v (0 : Fin 2)] at h0
  rw [← qValue_greedy v (1 : Fin 2)] at h1
  simp only [qValue, trapMDP, Fin.sum_univ_two] at h0 h1
  simp at h0 h1
  linarith

/-- **Alternating control: two states swap each step.**
One action, deterministic swap `0 ↔ 1`, rewards `0` in `0` and `1`
in `1`. -/
noncomputable def altMDP : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 0 then 0 else 1
  prob s _ s' := if s' = 1 - s then 1 else 0

/-- **Alternating control is stochastic.** -/
theorem altMDP_stochastic : altMDP.Stochastic := by
  refine ⟨?_, ?_⟩
  · intro s a s'
    simp only [altMDP]
    split <;> norm_num
  · intro s a
    simp only [altMDP]
    fin_cases s <;> simp

/-- **Alternating control is communicating.** -/
theorem altMDP_communicating : altMDP.Communicating altMDP_stochastic := by
  rw [MDP.communicating_iff]
  intro s t hne
  refine ⟨fun _ => Unit.unit, ?_⟩
  have htail : ∀ n : ℕ, MDP.hittingTimeTail altMDP altMDP_stochastic
      (fun _ => Unit.unit) s t (n + 1) = 0 := by
    intro n
    rw [MDP.hittingTimeTail_succ altMDP altMDP_stochastic _ s t n]
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases s <;> fin_cases t <;> simp_all [altMDP]
  have hev : MDP.hittingTimeTail altMDP altMDP_stochastic
      (fun _ => Unit.unit) s t =ᶠ[(Filter.atTop : Filter ℕ)]
      (fun _ : ℕ => (0 : ENNReal)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    cases m with
    | zero => simpa using htail 0
    | succ m => simpa [Nat.add_comm] using htail (m + 1)
  exact tendsto_const_nhds.congr' hev.symm

/-- **Alternating control has diameter one.** -/
theorem altMDP_diameter_one : altMDP.diameter altMDP_stochastic = 1 := by
  have htail1 : ∀ s t : Fin 2, s ≠ t → ∀ n : ℕ,
      MDP.hittingTimeTail altMDP altMDP_stochastic
        (fun _ => Unit.unit) s t (n + 1) = 0 := by
    intro s t hne n
    rw [MDP.hittingTimeTail_succ altMDP altMDP_stochastic _ s t n]
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases s <;> fin_cases t <;> simp_all [altMDP]
  have hexp : ∀ s t : Fin 2, s ≠ t →
      MDP.expectedHittingTime altMDP altMDP_stochastic
        (fun _ => Unit.unit) s t = 1 := by
    intro s t hne
    have hne0 : ∀ n : ℕ, n ≠ 0 →
        MDP.hittingTimeTail altMDP altMDP_stochastic
          (fun _ => Unit.unit) s t n = 0 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact htail1 s t hne k
    unfold MDP.expectedHittingTime
    rw [tsum_eq_single 0 hne0]
    exact MDP.hittingTimeTail_zero altMDP altMDP_stochastic _ s t
  have hle : altMDP.diameter altMDP_stochastic ≤ 1 := by
    unfold MDP.diameter
    apply iSup_le
    intro s
    apply iSup_le
    intro t
    apply iSup_le
    intro hne
    apply iInf_le_of_le (fun _ => Unit.unit)
    rw [hexp s t hne]
  have hge : 1 ≤ altMDP.diameter altMDP_stochastic := by
    unfold MDP.diameter
    apply le_iSup_of_le (0 : Fin 2)
    apply le_iSup_of_le (1 : Fin 2)
    apply le_iSup_of_le (by decide : (0 : Fin 2) ≠ 1)
    apply le_iInf
    intro π
    exact MDP.one_le_expectedHittingTime altMDP altMDP_stochastic π 0 1
  exact le_antisymm hle hge

/-- **Alternating span at `γ = 1 / 2` equals `2 / 3`.**
The actual span of `optimalValue` between the two states is positive. -/
theorem altMDP_span_at_half :
    |optimalValue altMDP (1 / 2) altMDP_stochastic (by norm_num) (by norm_num) 0 -
     optimalValue altMDP (1 / 2) altMDP_stochastic (by norm_num) (by norm_num) 1| =
      2 / 3 := by
  set V := optimalValue altMDP (1 / 2) altMDP_stochastic (by norm_num) (by norm_num) with hV
  have hfix : bellman altMDP (1 / 2 : ℝ) V = V :=
    bellman_optimalValue (M := altMDP) (γ := (1 / 2 : ℝ)) altMDP_stochastic (by norm_num) (by norm_num)
  have h0 := congrFun hfix (0 : Fin 2)
  have h1 := congrFun hfix (1 : Fin 2)
  rw [← qValue_greedy (M := altMDP) (γ := (1 / 2 : ℝ)) V (0 : Fin 2)] at h0
  rw [← qValue_greedy (M := altMDP) (γ := (1 / 2 : ℝ)) V (1 : Fin 2)] at h1
  simp only [qValue, altMDP, Fin.sum_univ_two] at h0 h1
  simp at h0 h1
  -- h0 : V 0 = 1 / 2 * V 1, h1 : V 1 = 1 + 1 / 2 * V 0 after normalization
  have hV0 : V 0 = 2 / 3 := by linarith
  have hV1 : V 1 = 4 / 3 := by linarith
  rw [hV0, hV1]
  norm_num

/-- **One-state two-action boundary control.**
One state, two distinguishable actions with deterministic rewards `0`
and `1`, deterministic self-loop transitions. -/
noncomputable def oneMDP : MDP (Fin 1) (Fin 2) ℝ where
  reward _ a := if a = 0 then 0 else 1
  prob _ _ _ := 1

/-- **One-state control is stochastic.** -/
theorem oneMDP_stochastic : oneMDP.Stochastic := by
  refine ⟨?_, ?_⟩
  · intro s a s'
    simp only [oneMDP]
    exact zero_le_one
  · intro s a
    simp only [oneMDP, Fin.sum_univ_one]

/-- **One-state control has diameter zero.** -/
theorem oneMDP_diameter_zero : oneMDP.diameter oneMDP_stochastic = 0 := by
  unfold MDP.diameter
  simp

/-- **One-state discounted value at `γ = 0` is `1`.** -/
theorem oneMDP_value_at_zero :
    optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num) 0 = 1 := by
  set V := optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num) with hV
  have hfix : bellman oneMDP (0 : ℝ) V (0 : Fin 1) = V (0 : Fin 1) :=
    congrFun (bellman_optimalValue (M := oneMDP) (γ := (0 : ℝ))
      oneMDP_stochastic (by norm_num) (by norm_num))
      (0 : Fin 1)
  have hle : policyBellman oneMDP (0 : ℝ) (fun _ => (1 : Fin 2)) V (0 : Fin 1) ≤
      bellman oneMDP (0 : ℝ) V (0 : Fin 1) :=
    policyBellman_le_bellman _ _ _
  have hpol : policyBellman oneMDP (0 : ℝ) (fun _ => (1 : Fin 2)) V (0 : Fin 1) = 1 := by
    simp [policyBellman, qValue, oneMDP]
  have hall : ∀ a : Fin 2, qValue oneMDP 0 V 0 a ≤ 1 := by
    intro a
    unfold qValue
    simp only [zero_mul, add_zero]
    change (if a = 0 then (0 : ℝ) else 1) ≤ 1
    by_cases ha : a = 0 <;> simp [ha]
  have hub : bellman oneMDP (0 : ℝ) V (0 : Fin 1) ≤ 1 := by
    rw [← qValue_greedy V (0 : Fin 1)]
    exact hall (greedy oneMDP 0 V 0)
  linarith

/-- **One-state greedy action at `γ = 0` is `1`.** -/
theorem oneMDP_greedy_at_zero :
    greedy oneMDP 0 (optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num)) 0 = 1 := by
  set V := optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num) with hV
  set act := greedy oneMDP 0 V 0 with hact
  have hloc : qValue oneMDP (0 : ℝ) V 0 act = (if act = 0 then (0 : ℝ) else 1) := by
    simp only [qValue, zero_mul, add_zero]
    rfl
  have hq : qValue oneMDP (0 : ℝ) V 0 act = bellman oneMDP (0 : ℝ) V 0 :=
    qValue_greedy _ _
  have hfix : bellman oneMDP (0 : ℝ) V 0 = V 0 :=
    congrFun (bellman_optimalValue (M := oneMDP) (γ := (0 : ℝ))
      oneMDP_stochastic (by norm_num) (by norm_num))
      (0 : Fin 1)
  have hV1 : V 0 = 1 := oneMDP_value_at_zero
  have hqa : qValue oneMDP (0 : ℝ) V 0 act = 1 := by
    rw [hq, hfix, hV1]
  have hif : (if act = 0 then (0 : ℝ) else 1) = 1 := hloc.symm.trans hqa
  by_cases ha : act = 0
  · simp [ha] at hif
  · have hlt := act.isLt
    have hval : act.val = 1 := by
      have hne : act.val ≠ 0 := by
        intro hcon
        apply ha
        apply Fin.ext
        simpa using hcon
      omega
    exact Fin.ext hval

/-- **One-state greedy action at `γ = 0` is unique.**
Any action attaining the Bellman maximum at the discounted optimum is
action `1`. -/
theorem oneMDP_greedy_unique (a : Fin 2)
    (h : qValue oneMDP (0 : ℝ)
      (optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num)) 0 a =
      bellman oneMDP (0 : ℝ)
        (optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num)) 0) :
    a = 1 := by
  have hV1 : optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num) 0 = 1 :=
    oneMDP_value_at_zero
  have hfix : bellman oneMDP (0 : ℝ)
        (optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num)) 0 =
      optimalValue oneMDP 0 oneMDP_stochastic (by norm_num) (by norm_num) 0 :=
    congrFun (bellman_optimalValue (M := oneMDP) (γ := (0 : ℝ))
      oneMDP_stochastic (by norm_num) (by norm_num))
      (0 : Fin 1)
  have hif : (if a = 0 then (0 : ℝ) else 1) = 1 := by
    have h' := h
    rw [hfix, hV1] at h'
    simpa [qValue, oneMDP] using h'
  by_cases ha : a = 0
  · simp [ha] at hif
  · have hlt := a.isLt
    have hval : a.val = 1 := by
      have hne : a.val ≠ 0 := by
        intro hcon
        apply ha
        apply Fin.ext
        simpa using hcon
      omega
    exact Fin.ext hval

end AverageRewardExistenceTests

end Cslib.Algorithms.Lean.MarkovDecision
