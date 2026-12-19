/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GittinsIndex

/-!
# Tests for the Gittins index of a finite Markov arm

The flip arm alternates deterministically between two states and pays `1` in `true` and `0`
in `false`. The tests check the trajectory law and the stopped sums on it, the stopping-rule
conventions (time `0` is the source's round `1`), and the index API on it and on arms with a
constant reward.
-/

set_option autoImplicit false

open Finset Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision.GittinsIndexTests

open MarkovArm StoppingRule

/-- The flip arm: from `x` move to `!x`; reward `1` in `true`, `0` in `false`. -/
noncomputable def flip : MarkovArm Bool where
  P := Matrix.of fun x y => if y = !x then 1 else 0
  P_mem := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · cases x <;> cases y <;> simp
    · cases x <;> simp
  r x := if x then 1 else 0

/-- Never stop. -/
def never {S : Type} : StoppingRule S := fun _ _ => false

/-- Stop at time `1` (the source's `τ = 2`). -/
def stopAtOne {S : Type} : StoppingRule S := fun t _ => decide (t = 1)

/-! ## Stopping-rule conventions -/

private theorem gittins_t1_x_expect_zero {S : Type} [Fintype S] [DecidableEq S]
    (X : MarkovArm S) (x : S) (F : History S Unit 0 → ℝ) :
    X.expect x 0 F = F x := by
  have hlaw : ∀ h : History S Unit 0,
      (X.law x 0 h).toReal * F h = (if h = x then F h else 0) := by
    intro h
    have hl := HistoryPolicy.law_toReal_apply X.mdp X.mdp_stochastic
      MarkovArm.playPolicy x 0 h
    have h' : (X.law x 0 h).toReal =
        HistoryPolicy.weight X.mdp MarkovArm.playPolicy x 0 h := hl
    rw [h']
    simp only [HistoryPolicy.weight, HistoryPolicy.factors, History.origin,
      List.prod_nil]
    by_cases heq : h = x
    · simp [heq]
    · simp [heq]
  simp only [MarkovArm.expect, hlaw]
  exact Fintype.sum_ite_eq' x F

/-- The first exit never stops at time `0`, whatever the set and the state. -/
theorem firstExit_zero {S : Type} (C : Set S) (x : S) : firstExit C 0 x = false := by
  rfl

/-- The rule that never stops is running at every time. -/
theorem running_never {S : Type} (t : ℕ) (h : History S Unit t) :
    (never : StoppingRule S).running t h = true := by
  induction t with
  | zero => rfl
  | succ t ih => simp [StoppingRule.running, ih, never]

/-- The rule that stops at time `1` runs at time `0` only. -/
theorem running_stopAtOne {S : Type} (t : ℕ) (h : History S Unit t) :
    (stopAtOne : StoppingRule S).running t h = decide (t = 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [StoppingRule.running, ih, stopAtOne]
    cases t <;> rfl

/-! ## The trajectory law -/

/-- One step of the flip arm from `true` lands in `false` with probability one. -/
theorem flip_law_one :
    (flip.law true 1 (true, (), false)).toReal = 1 ∧
      (flip.law true 1 (true, (), true)).toReal = 0 := by
  have h0 : (flip.law true 0 true).toReal = 1 := by
    have h := HistoryPolicy.law_toReal_apply flip.mdp flip.mdp_stochastic
      MarkovArm.playPolicy true 0 true
    have h' : (flip.law true 0 true).toReal =
        HistoryPolicy.weight flip.mdp MarkovArm.playPolicy true 0 true := h
    rw [h']
    simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin]
  have hs : ∀ s : Bool, (flip.law true 1 (true, (), s)).toReal =
      (flip.law true 0 true).toReal * (MarkovArm.playPolicy.actionLaw 0 true ()).toReal *
        flip.mdp.prob (@History.last Bool Unit 0 true) () s := by
    intro s
    have h := HistoryPolicy.law_toReal_apply_succ flip.mdp flip.mdp_stochastic
      MarkovArm.playPolicy true 0 true () s
    simpa [MarkovArm.law] using h
  have hact : (MarkovArm.playPolicy.actionLaw 0 true ()).toReal = 1 := by
    simp [MarkovArm.playPolicy, ENNReal.toReal_one]
  have hlast : @History.last Bool Unit 0 true = true := rfl
  have hp0 : flip.mdp.prob true () false = 1 := rfl
  have hp1 : flip.mdp.prob true () true = 0 := rfl
  refine ⟨?_, ?_⟩
  · simp [hs false, h0, hact, hlast, hp0]
  · simp [hs true, h0, hact, hlast, hp1]

/-- The prevailing charge is the running minimum along the history. -/
theorem prevailingCharge_two {S : Type} (g : S → ℝ) (x y z : S) :
    MarkovArm.prevailingCharge g 2 ((x, (), y), (), z) = min (min (g x) (g y)) (g z) := by
  rfl

/-! ## Stopped sums -/

/-- Stopping at time `1` collects exactly the current value, on every arm. -/
theorem stoppedSum_stopAtOne {S : Type} [Fintype S] [DecidableEq S] (X : MarkovArm S)
    {α : ℝ} (f : S → ℝ) (x : S) : X.stoppedSum α stopAtOne f x = f x := by
  have hrun : ∀ (t : ℕ) (h : History S Unit t),
      (stopAtOne : StoppingRule S).running t h = decide (t = 0) :=
    fun t h => running_stopAtOne t h
  have hterm0 : α ^ (0 : ℕ) * X.expect x 0
      (fun h => if (stopAtOne : StoppingRule S).running 0 h then f (History.last 0 h) else 0) =
      f x := by
    have h1 : ∀ h : History S Unit 0,
        (if (stopAtOne : StoppingRule S).running 0 h then f (History.last 0 h) else 0) =
          f (History.last 0 h) := by
      intro h
      simp [hrun 0 h]
    simp only [h1]
    simp only [gittins_t1_x_expect_zero, pow_zero, one_mul, History.last]
  have htermN : ∀ t : ℕ, t ≠ 0 → α ^ t * X.expect x t
      (fun h => if (stopAtOne : StoppingRule S).running t h then f (History.last t h) else 0) =
      0 := by
    intro t ht
    have hexp : X.expect x t
        (fun h => if (stopAtOne : StoppingRule S).running t h then f (History.last t h) else 0) =
        0 := by
      have h0 : ∀ h : History S Unit t,
          (if (stopAtOne : StoppingRule S).running t h then f (History.last t h) else 0) = 0 := by
        intro h
        simp [hrun t h, ht]
      simp [MarkovArm.expect, h0]
    simp [hexp]
  simp only [MarkovArm.stoppedSum]
  rw [tsum_eq_single 0 (fun t ht => htermN t ht), hterm0]

/-- For a discount `0 ≤ α < 1`, played forever from `true`, the flip arm pays `1` at the even
times: `∑_t α^(2t) = 1 / (1 - α^2)`. -/
theorem flip_stoppedSum_never {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    flip.stoppedSum α never flip.r true = 1 / (1 - α ^ 2) := by
  have hcond : ∀ x : Bool, (never : StoppingRule Bool) 0 x = false :=
    fun _ => rfl
  have hshift : ∀ x : Bool, (never : StoppingRule Bool).shift x = never :=
    fun _ => rfl
  have hrT : flip.r true = (1 : ℝ) := rfl
  have hrF : flip.r false = (0 : ℝ) := rfl
  have hPtt : flip.P true true = (0 : ℝ) := rfl
  have hPtf : flip.P true false = (1 : ℝ) := rfl
  have hPft : flip.P false true = (1 : ℝ) := rfl
  have hPff : flip.P false false = (0 : ℝ) := rfl
  have e1 := flip.stoppedSum_eq hα0 hα1 never flip.r true
  have e2 := flip.stoppedSum_eq hα0 hα1 never flip.r false
  simp only [hcond, Bool.false_eq_true, ite_false, hshift, hrT,
    Fintype.sum_bool, hPtt, hPtf, zero_mul, one_mul, zero_add] at e1
  simp only [hcond, Bool.false_eq_true, ite_false, hshift, hrF,
    Fintype.sum_bool, hPft, hPff, zero_mul, one_mul, add_zero, zero_add] at e2
  have hα2 : α ^ 2 < 1 := by
    have h1 : (0 : ℝ) < (1 - α) * (1 + α) := mul_pos (by linarith) (by linarith)
    have h2 : (1 - α) * (1 + α) = 1 - α ^ 2 := by ring
    linarith
  have hne : (1 : ℝ) - α ^ 2 ≠ 0 := ne_of_gt (by linarith)
  have hV : flip.stoppedSum α never flip.r true
      = 1 + α ^ 2 * flip.stoppedSum α never flip.r true := by
    calc flip.stoppedSum α never flip.r true
        = 1 + α * flip.stoppedSum α never flip.r false := e1
      _ = 1 + α * (α * flip.stoppedSum α never flip.r true) := by rw [e2]
      _ = 1 + α ^ 2 * flip.stoppedSum α never flip.r true := by ring
  have hsol : flip.stoppedSum α never flip.r true * (1 - α ^ 2) = 1 := by
    linear_combination hV
  exact (eq_div_iff hne).mpr hsol

/-- For a discount `0 ≤ α < 1`, the discounted time of the rule that never stops is
`1 / (1 - α)`. -/
theorem stoppedSum_never_one {S : Type} [Fintype S] [DecidableEq S] (X : MarkovArm S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x : S) :
    X.stoppedSum α never (fun _ => 1) x = 1 / (1 - α) := by
  have hmass : ∀ t : ℕ, X.expect x t (fun _ => 1) = 1 := by
    intro t
    unfold MarkovArm.expect
    simp only [mul_one]
    have hsum : ∑ h : History S Unit t, (X.law x t h : ENNReal) = 1 := by
      have h := PMF.tsum_coe (X.law x t)
      rw [tsum_fintype] at h
      exact h
    have htop : (∑ h : History S Unit t, (X.law x t h : ENNReal)).toReal
        = ∑ h : History S Unit t, (X.law x t h).toReal :=
      ENNReal.toReal_sum (s := Finset.univ) (fun h _ => PMF.apply_ne_top _ h)
    rw [hsum] at htop
    rw [ENNReal.toReal_one] at htop
    exact htop.symm
  unfold MarkovArm.stoppedSum
  simp only [running_never, ite_true, hmass, mul_one]
  rw [one_div]
  exact tsum_geometric_of_lt_one hα0 hα1

/-! ## The index -/

/-- For a discount `0 ≤ α < 1`, an arm with a constant reward `c` has index `c` in every
state. -/
theorem gittinsIndex_const {S : Type} [Fintype S] [DecidableEq S] (X : MarkovArm S) {c : ℝ}
    (hc : ∀ y, X.r y = c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x : S) :
    X.gittinsIndex α x = c := by
  apply le_antisymm
  · exact X.gittinsIndex_le hα0 hα1 (fun y => le_of_eq (hc y)) x
  · rw [← hc x]
    exact X.r_le_gittinsIndex hα0 hα1 x

/-- For a discount `0 ≤ α < 1`, the state of largest reward of the flip arm has index `1`. -/
theorem flip_gittinsIndex_true {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    flip.gittinsIndex α true = 1 := by
  have h1 : flip.r true = (1 : ℝ) := rfl
  have h0 : flip.r false = (0 : ℝ) := rfl
  have hle : ∀ y : Bool, flip.r y ≤ 1 := by
    intro y
    cases y
    · rw [h0]
      norm_num
    · rw [h1]
  apply le_antisymm
  · exact flip.gittinsIndex_le hα0 hα1 hle true
  · rw [← h1]
    exact flip.r_le_gittinsIndex hα0 hα1 true

/-- For a discount `0 ≤ α < 1`, retiring at once is optimal at the charge equal to the index,
and not at any smaller charge. -/
theorem retirementValue_at_index {S : Type} [Fintype S] [DecidableEq S] (X : MarkovArm S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x : S) :
    X.retirementValue α (X.gittinsIndex α x) x = 0 ∧
      ∀ γ < X.gittinsIndex α x, 0 < X.retirementValue α γ x := by
  constructor
  · exact (X.retirementValue_eq_zero_iff hα0 hα1 (X.gittinsIndex α x) x).mpr le_rfl
  · intro γ hγ
    have hne : X.retirementValue α γ x ≠ 0 := by
      intro heq
      have hle := (X.retirementValue_eq_zero_iff hα0 hα1 γ x).mp heq
      exact (not_le_of_gt hγ) hle
    exact lt_of_le_of_ne (X.retirementValue_nonneg hα0 hα1 γ x) (Ne.symm hne)

#print axioms flip_stoppedSum_never
#print axioms gittinsIndex_const
#print axioms retirementValue_at_index

end Cslib.Algorithms.Lean.MarkovDecision.GittinsIndexTests
