/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MatchingPennies
public import MathlibExt.GameTheory.PayoffGeometry
public import MathlibExt.GameTheory.PrisonersDilemmaPayoffGeometry
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Examples for `MathlibExt.GameTheory.PayoffGeometry`.

* Guided calculation: in the prisoner's dilemma `Payoffs.classic = (5, 3, 1, 0)` each minmax
  payoff is `1`, mutual cooperation pays `3`, and `(3, 3)` is feasible and strictly individually
  rational. Independent uniform mixing pays `9/4` each.
* Boundary: the sucker outcome `(0, 5)`, and the non-pure lottery `(1/2, 3)`, are feasible but
  not individually rational.
* Transfer: with `(T, R, P, S) = (4, 3, 2, 1)` each minmax payoff is `2`. Dropping `S ≤ P` or
  `P ≤ T` breaks `minmax = P`.
* Correlated versus independent: in a split-reward game `(1/2, 1/2)` is feasible, by a fair
  public coin, but no independent mixed profile attains it.
* Conventions: in matching pennies the pure minmax payoff is `1` and the mixed one is `0`.
* A profile that holds a player to the minmax payoff need not be a Nash equilibrium, a Nash
  payoff can exceed the minmax payoff, and strict individual rationality does not imply strict
  domination of a given Nash payoff.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.PayoffGeometry

open MathlibExt.GameTheory MathlibExt.GameTheory.StrategicGame Convexity Finset
open MathlibExt.GameTheory.RepeatedPrisonersDilemma
open MathlibExt.GameTheory.MixedNashExistence (expectedPayoff pureExpectedPayoff
  expectedPayoff_fin_two)

/-- The uniform mixed strategy on `Bool`. -/
noncomputable def uniform : StdSimplex ℝ Bool :=
  StdSimplex.duple true false (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

theorem uniform_weights (b : Bool) : uniform.weights b = 1 / 2 := by
  cases b <;> simp [uniform]

/-- Two-player payoffs over `Bool` actions, expanded into the four pure profiles. -/
theorem expectedPayoff_bool (u : Fin 2 → (Fin 2 → Bool) → ℝ) (σ : Fin 2 → StdSimplex ℝ Bool)
    (i : Fin 2) :
    expectedPayoff u σ i =
      (σ 0).weights true * (σ 1).weights true * u i ![true, true] +
      (σ 0).weights true * (σ 1).weights false * u i ![true, false] +
      ((σ 0).weights false * (σ 1).weights true * u i ![false, true] +
      (σ 0).weights false * (σ 1).weights false * u i ![false, false]) := by
  rw [expectedPayoff_fin_two]
  simp only [LemkeHowsonWanted.bilinPayoff, Fintype.sum_bool]
  have h : ∀ a b : Bool, (piFinTwoEquiv fun _ : Fin 2 => Bool).symm (a, b) = ![a, b] := by
    intro a b
    funext j
    fin_cases j <;> rfl
  simp only [h]
  ring

/-! ### Guided calculation: the prisoner's dilemma `(5, 3, 1, 0)` -/

open Payoffs

/-- The prisoner's dilemma stage game of `g`: players `0` and `1`, `true` = cooperate. -/
local notation "pdGame" g => EvolutionaryGame.symmetricGame (Payoffs.stage g)

theorem pd_payoff_zero (g : Payoffs) (a : Fin 2 → Bool) :
    (pdGame g).payoff 0 a = g.stage (a 0) (a 1) :=
  rfl

theorem pd_payoff_one (g : Payoffs) (a : Fin 2 → Bool) :
    (pdGame g).payoff 1 a = g.stage (a 1) (a 0) :=
  rfl

/-- Both players' minmax payoffs are `1`, and mutual cooperation pays `3`. -/
example (i : Fin 2) : (pdGame classic).minmaxPayoff i = 1 ∧
    (pdGame classic).payoff i (fun _ => true) = 3 :=
  ⟨classic_minmaxPayoff i, classic_payoff_cooperate i⟩

theorem classic_cooperate_feasible_isStrictlyIndividuallyRational :
    (pdGame classic).payoffVector (fun _ => true) ∈ (pdGame classic).feasiblePayoffs ∧
      (pdGame classic).IsStrictlyIndividuallyRational
        ((pdGame classic).payoffVector fun _ => true) := by
  refine ⟨payoffVector_mem_feasiblePayoffs _ _, fun i => ?_⟩
  rw [classic_minmaxPayoff]
  simp only [payoffVector, classic_payoff_cooperate]
  norm_num

/-- Mutual defection is a Nash equilibrium whose payoff equals the minmax payoff, and mutual
cooperation strictly dominates it. -/
theorem classic_defect_nash_eq_minmax_lt_cooperate (i : Fin 2) :
    (pdGame classic).IsNash (fun _ => false) ∧
      (pdGame classic).payoff i (fun _ => false) = (pdGame classic).minmaxPayoff i ∧
      (pdGame classic).payoff i (fun _ => false) < (pdGame classic).payoff i fun _ => true := by
  refine ⟨(classic.symmetricGame_stage_isNash_iff classic_reward_lt_temptation
    classic_sucker_lt_punishment _).2 rfl, ?_, ?_⟩
  · rw [classic_minmaxPayoff, stageGame_payoff_defect]
    rfl
  · rw [stageGame_payoff_defect, classic_payoff_cooperate]
    norm_num [classic]

/-- Independent uniform mixing pays each player `(3 + 0 + 5 + 1) / 4 = 9/4`, a feasible point. -/
theorem classic_uniform_expectedPayoff (i : Fin 2) :
    expectedPayoff (pdGame classic).payoff (fun _ => uniform) i = 9 / 4 := by
  rw [expectedPayoff_bool]
  simp only [uniform_weights]
  fin_cases i <;> norm_num [pd_payoff_zero, pd_payoff_one, stage, classic]

theorem classic_uniform_feasible :
    (fun _ : Fin 2 => (9 / 4 : ℝ)) ∈ (pdGame classic).feasiblePayoffs := by
  have h := (pdGame classic).expectedPayoff_mem_feasiblePayoffs fun _ => uniform
  simpa only [classic_uniform_expectedPayoff] using h

/-! ### Boundary: feasible but not individually rational -/

/-- Player `0` cooperates and player `1` defects. -/
def suckerProfile : Fin 2 → Bool :=
  ![true, false]

theorem classic_payoffVector_sucker : (pdGame classic).payoffVector suckerProfile = ![0, 5] := by
  funext i
  fin_cases i <;> norm_num [payoffVector, pd_payoff_zero, pd_payoff_one, suckerProfile, stage,
    classic]

/-- The sucker outcome pays `(0, 5)`: it is feasible, but player `0` gets less than the minmax
payoff `1`. -/
theorem classic_sucker_feasible_not_individuallyRational :
    (pdGame classic).payoffVector suckerProfile ∈ (pdGame classic).feasiblePayoffs ∧
      ¬ (pdGame classic).IsIndividuallyRational
        ((pdGame classic).payoffVector suckerProfile) := by
  refine ⟨payoffVector_mem_feasiblePayoffs _ _, fun h => ?_⟩
  have h0 := h 0
  rw [classic_minmaxPayoff, classic_payoffVector_sucker] at h0
  norm_num at h0

/-- A non-pure feasible payoff below a minmax payoff: a fair public coin between the sucker
outcome and mutual defection pays `1/2` to player `0` and `3` to player `1`. -/
theorem classic_lottery_feasible_not_individuallyRational :
    (![1 / 2, 3] : Fin 2 → ℝ) ∈ (pdGame classic).feasiblePayoffs ∧
      ¬ (pdGame classic).IsIndividuallyRational ![1 / 2, 3] := by
  refine ⟨?_, fun h => ?_⟩
  · have hmem : _ ∈ (pdGame classic).feasiblePayoffs := convex_convexHull ℝ _
      ((pdGame classic).payoffVector_mem_feasiblePayoffs suckerProfile)
      ((pdGame classic).payoffVector_mem_feasiblePayoffs fun _ => false)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hmem using 1
    funext i
    fin_cases i <;> norm_num [payoffVector, pd_payoff_zero, pd_payoff_one, suckerProfile, stage,
      classic]
  · have h0 := h 0
    rw [classic_minmaxPayoff] at h0
    norm_num at h0

/-! ### Transfer: another prisoner's dilemma, and the hypotheses of the minmax theorem -/

/-- Changing the payoffs to `(T, R, P, S) = (4, 3, 2, 1)` changes each minmax payoff to `2`. -/
theorem transfer_minmaxPayoff (i : Fin 2) :
    (pdGame (⟨4, 3, 2, 1⟩ : Payoffs)).minmaxPayoff i = 2 :=
  Payoffs.stageGame_minmaxPayoff _ (by norm_num) (by norm_num) i

/-- Without `S ≤ P` the minmax payoff need not be `P`: with `(T, R, P, S) = (5, 3, 0, 1)`,
cooperating secures `1 > P = 0` against every opponent strategy. -/
theorem minmaxPayoff_ne_punishment_of_punishment_lt_sucker :
    (pdGame (⟨5, 3, 0, 1⟩ : Payoffs)).minmaxPayoff 0 ≠ 0 := by
  have h : (1 : ℝ) ≤ (pdGame (⟨5, 3, 0, 1⟩ : Payoffs)).minmaxPayoff 0 := by
    refine le_minmaxPayoff _ _ fun σ => le_trans ?_
      (pureExpectedPayoff_le_bestResponseValue _ _ σ true)
    refine le_expectedPayoff_of_forall _ _ _ _ fun a ha => ?_
    have ha0 : a 0 = true := by
      by_contra hne
      apply ha 0
      simp only [Function.update_self, StdSimplex.weights_single]
      exact Finsupp.single_eq_of_ne hne
    rw [pd_payoff_zero, ha0]
    cases a 1 <;> norm_num [Payoffs.stage]
  intro h0
  rw [h0] at h
  norm_num at h

/-- Without `P ≤ T` the minmax payoff need not be `P`: with `(T, R, P, S) = (1, 3, 2, 0)`,
uniform mixing by the opponent holds player `0` to `3/2 < P = 2`. -/
theorem minmaxPayoff_lt_punishment_of_temptation_lt_punishment :
    (pdGame (⟨1, 3, 2, 0⟩ : Payoffs)).minmaxPayoff 0 < 2 := by
  refine lt_of_le_of_lt (minmaxPayoff_le_bestResponseValue _ _ fun _ => uniform) ?_
  refine lt_of_le_of_lt (sup'_le _ _ fun b _ => ?_) (by norm_num : (3 / 2 : ℝ) < 2)
  unfold pureExpectedPayoff
  rw [expectedPayoff_bool]
  cases b <;> norm_num [uniform_weights, pd_payoff_zero, stage, Function.update]

/-! ### Correlated lotteries versus independent mixing -/

/-- Player 0 is paid at `(true, true)`, player 1 at `(false, false)`, nobody otherwise. -/
def splitGame : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i σ :=
    if i = 0 then (if σ 0 = true ∧ σ 1 = true then 1 else 0)
    else (if σ 0 = false ∧ σ 1 = false then 1 else 0)
  strategy_nonempty _ := inferInstance

/-- A fair public coin between `(true, true)` and `(false, false)` pays `(1/2, 1/2)`. -/
theorem splitGame_half_feasible : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ splitGame.feasiblePayoffs := by
  have hmem : _ ∈ splitGame.feasiblePayoffs := convex_convexHull ℝ _
    (splitGame.payoffVector_mem_feasiblePayoffs fun _ => true)
    (splitGame.payoffVector_mem_feasiblePayoffs fun _ => false) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert hmem using 1
  funext i
  fin_cases i <;> simp [payoffVector, splitGame]

/-- The same point as the payoff of an explicit correlated lottery. -/
theorem splitGame_half_eq_lotteryPayoff :
    ∃ μ : StdSimplex ℝ (Fin 2 → Bool), splitGame.lotteryPayoff μ = fun _ => 1 / 2 :=
  (splitGame.mem_feasiblePayoffs_iff _).1 splitGame_half_feasible

/-- **No independent profile attains `(1/2, 1/2)`.** With `p, q` the probabilities of `true`,
the expected payoffs are `p q` and `(1 - p) (1 - q)`. Both equal to `1/2` would force
`p (1 - q) = 0`, yet `p q (1 - p) (1 - q) = 1/4`. -/
theorem splitGame_half_not_independent :
    ¬ ∃ σ : Fin 2 → StdSimplex ℝ Bool,
      (fun i => expectedPayoff splitGame.payoff σ i) = fun _ => 1 / 2 := by
  rintro ⟨σ, hσ⟩
  have h0 : (σ 0).weights true * (σ 1).weights true = 1 / 2 := by
    have h := congr_fun hσ 0
    rw [expectedPayoff_bool] at h
    simpa [splitGame] using h
  have h1 : (σ 0).weights false * (σ 1).weights false = 1 / 2 := by
    have h := congr_fun hσ 1
    rw [expectedPayoff_bool] at h
    simpa [splitGame] using h
  have t0 : (σ 0).weights true + (σ 0).weights false = 1 := by
    simpa [Fintype.sum_bool] using (σ 0).total_of_fintype
  have t1 : (σ 1).weights true + (σ 1).weights false = 1 := by
    simpa [Fintype.sum_bool] using (σ 1).total_of_fintype
  set p := (σ 0).weights true
  set p' := (σ 0).weights false
  set q := (σ 1).weights true
  set q' := (σ 1).weights false
  have hp : 0 ≤ p := (σ 0).weights_nonneg _
  have hp' : 0 ≤ p' := (σ 0).weights_nonneg _
  have hq : 0 ≤ q := (σ 1).weights_nonneg _
  have hq' : 0 ≤ q' := (σ 1).weights_nonneg _
  have hcross : p * q' + p' * q = 0 := by
    have : (p + p') * (q + q') = 1 := by rw [t0, t1, one_mul]
    nlinarith
  have hz : p * q' = 0 := by nlinarith [mul_nonneg hp hq', mul_nonneg hp' hq]
  have : (p * q) * (p' * q') = (p * q') * (p' * q) := by ring
  rw [h0, h1, hz, zero_mul] at this
  norm_num at this

/-! ### Pure versus mixed minmax: matching pennies -/

/-- Against any pure action of the opponent, player 0 can match: the pure minmax payoff is `1`. -/
theorem matchingPennies_pureMinmaxPayoff : matchingPennies.pureMinmaxPayoff 0 = 1 := by
  apply le_antisymm
  · refine (inf'_le _ (mem_univ fun _ => true)).trans (sup'_le _ _ fun b _ => ?_)
    cases b <;> simp [matchingPennies, Function.update]
  · refine le_inf' _ _ fun a _ => ?_
    refine le_sup'_of_le _ (mem_univ (a 1)) ?_
    simp [matchingPennies]

/-- With mixing, the opponent's fair coin holds player 0 to `0`, and player 0 can always get
`0`: the mixed minmax payoff is `0`. -/
theorem matchingPennies_minmaxPayoff : matchingPennies.minmaxPayoff 0 = 0 := by
  apply le_antisymm
  · refine (minmaxPayoff_le_bestResponseValue _ _ fun _ => uniform).trans
      (sup'_le _ _ fun b _ => ?_)
    unfold pureExpectedPayoff
    rw [expectedPayoff_bool]
    cases b <;> simp [uniform_weights, matchingPennies, Function.update]
  · refine le_minmaxPayoff _ _ fun σ => ?_
    have et : pureExpectedPayoff matchingPennies.payoff σ 0 true =
        (σ 1).weights true - (σ 1).weights false := by
      unfold pureExpectedPayoff
      rw [expectedPayoff_bool]
      simp [matchingPennies, Function.update]
      ring
    have ef : pureExpectedPayoff matchingPennies.payoff σ 0 false =
        (σ 1).weights false - (σ 1).weights true := by
      unfold pureExpectedPayoff
      rw [expectedPayoff_bool]
      simp [matchingPennies, Function.update]
      ring
    have ht := pureExpectedPayoff_le_bestResponseValue matchingPennies 0 σ true
    have hf := pureExpectedPayoff_le_bestResponseValue matchingPennies 0 σ false
    rw [et] at ht
    rw [ef] at hf
    linarith

theorem matchingPennies_minmaxPayoff_lt_pureMinmaxPayoff :
    matchingPennies.minmaxPayoff 0 < matchingPennies.pureMinmaxPayoff 0 := by
  rw [matchingPennies_minmaxPayoff, matchingPennies_pureMinmaxPayoff]
  norm_num

/-- The minmax guarantee in matching pennies: against every `σ` some pure action earns at least
`0`. -/
example : ∀ σ : Fin 2 → StdSimplex ℝ Bool,
    ∃ a : Bool, 0 ≤ pureExpectedPayoff matchingPennies.payoff σ 0 a := by
  intro σ
  obtain ⟨a, ha⟩ := matchingPennies.exists_minmaxPayoff_le_pureExpectedPayoff 0 σ
  exact ⟨a, matchingPennies_minmaxPayoff ▸ ha⟩

/-- **Swapped quantifiers fail.** No single pure action of player `0` secures the minmax payoff
against every `σ`: the opponent's mismatching point mass holds it to `-1 < 0`. So the `∀ σ, ∃ a`
order of `exists_minmaxPayoff_le_pureExpectedPayoff` cannot be strengthened to `∃ a, ∀ σ`. -/
theorem matchingPennies_not_exists_forall_minmaxPayoff_le :
    ¬ ∃ a : Bool, ∀ σ : Fin 2 → StdSimplex ℝ Bool,
      matchingPennies.minmaxPayoff 0 ≤ pureExpectedPayoff matchingPennies.payoff σ 0 a := by
  rintro ⟨a, ha⟩
  have h := ha fun j => StdSimplex.single ((fun _ : Fin 2 => !a) j)
  rw [pureExpectedPayoff_single, matchingPennies_minmaxPayoff] at h
  cases a <;> simp [matchingPennies, Function.update] at h <;> norm_num at h

/-! ### Minmax profiles, Nash payoffs and domination -/

/-- Player 0 is paid when player 1 plays `true`; player 1 is paid for playing `true` and again
when player 0 plays `true`. -/
def generous : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i σ :=
    if i = 0 then (if σ 1 = true then 1 else 0)
    else (if σ 1 = true then 1 else 0) + (if σ 0 = true then 1 else 0)
  strategy_nonempty _ := inferInstance

theorem generous_payoff_nonneg (i : Fin 2) (a : Fin 2 → Bool) : 0 ≤ generous.payoff i a := by
  simp only [generous]
  split_ifs <;> norm_num

/-- The pure profile in which both play `false`. -/
noncomputable def allFalse : Fin 2 → StdSimplex ℝ Bool :=
  fun _ => StdSimplex.single false

theorem generous_bestResponseValue_allFalse_zero : generous.bestResponseValue 0 allFalse = 0 := by
  apply le_antisymm
  · rw [show allFalse = fun j => StdSimplex.single ((fun _ : Fin 2 => false) j) from rfl,
      bestResponseValue_single]
    exact sup'_le _ _ fun b _ => by cases b <;> simp [generous, Function.update]
  · exact le_trans (le_expectedPayoff_of_forall _ _ _ _ fun a _ => generous_payoff_nonneg 0 a)
      (pureExpectedPayoff_le_bestResponseValue _ _ _ true)

theorem generous_minmaxPayoff_zero : generous.minmaxPayoff 0 = 0 := by
  apply le_antisymm
  · exact (minmaxPayoff_le_bestResponseValue _ _ allFalse).trans
      generous_bestResponseValue_allFalse_zero.le
  · refine le_minmaxPayoff _ _ fun σ => le_trans ?_
      (pureExpectedPayoff_le_bestResponseValue _ _ σ true)
    exact le_expectedPayoff_of_forall _ _ _ _ fun a _ => generous_payoff_nonneg 0 a

theorem generous_minmaxPayoff_one : generous.minmaxPayoff 1 = 1 := by
  apply le_antisymm
  · refine (minmaxPayoff_le_bestResponseValue _ _ allFalse).trans ?_
    rw [show allFalse = fun j => StdSimplex.single ((fun _ : Fin 2 => false) j) from rfl,
      bestResponseValue_single]
    exact sup'_le _ _ fun b _ => by cases b <;> simp [generous, Function.update]
  · refine le_minmaxPayoff _ _ fun σ => le_trans ?_
      (pureExpectedPayoff_le_bestResponseValue _ _ σ true)
    refine le_expectedPayoff_of_forall _ _ _ _ fun a ha => ?_
    have ha1 : a 1 = true := by
      by_contra hne
      apply ha 1
      simp only [Function.update_self, StdSimplex.weights_single]
      exact Finsupp.single_eq_of_ne hne
    simp only [generous, ha1]
    split_ifs <;> norm_num

/-- `allFalse` holds player 0 to the minmax payoff, yet `(false, false)` is not a Nash
equilibrium: player 1 gains by switching to `true`. -/
theorem generous_minmaxProfile_not_isNash :
    generous.bestResponseValue 0 allFalse = generous.minmaxPayoff 0 ∧
      ¬ generous.IsNash fun _ => false := by
  refine ⟨by rw [generous_bestResponseValue_allFalse_zero, generous_minmaxPayoff_zero], ?_⟩
  rw [isNash_iff_update_le]
  intro h
  have h1 := h 1 true
  simp [generous, Function.update] at h1
  norm_num at h1

/-- The pure Nash equilibrium `(false, true)`. -/
def generousNash : Fin 2 → Bool :=
  ![false, true]

theorem generous_isNash : generous.IsNash generousNash := by
  rw [isNash_iff_update_le]
  intro i t
  fin_cases i <;> cases t <;> simp [generous, generousNash, Function.update]

/-- The Nash payoff `1` of player 0 strictly exceeds the minmax payoff `0`. -/
theorem generous_minmax_lt_nash : generous.minmaxPayoff 0 < generous.payoff 0 generousNash := by
  rw [generous_minmaxPayoff_zero]
  simp [generous, generousNash]

/-- **The reversed inequality fails.** Nash payoffs need not be at most the minmax payoffs. -/
theorem not_forall_isNash_payoff_le_minmaxPayoff :
    ¬ ∀ a : Fin 2 → Bool, generous.IsNash a → ∀ i, generous.payoff i a ≤ generous.minmaxPayoff i :=
  fun h => absurd (h generousNash generous_isNash 0) (not_le.2 generous_minmax_lt_nash)

/-- `(1/2, 3/2)` is feasible and strictly individually rational, but does not dominate the Nash
payoff `(1, 1)` of `generousNash`. -/
theorem generous_strictlyIR_not_dominating :
    (![1 / 2, 3 / 2] : Fin 2 → ℝ) ∈ generous.feasiblePayoffs ∧
      generous.IsStrictlyIndividuallyRational ![1 / 2, 3 / 2] ∧
      ¬ ∀ i, generous.payoff i generousNash < (![1 / 2, 3 / 2] : Fin 2 → ℝ) i := by
  refine ⟨?_, ?_, ?_⟩
  · have hmem : _ ∈ generous.feasiblePayoffs := convex_convexHull ℝ _
      (generous.payoffVector_mem_feasiblePayoffs fun _ => true)
      (generous.payoffVector_mem_feasiblePayoffs ![true, false])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hmem using 1
    funext i
    fin_cases i <;> simp [payoffVector, generous]
    norm_num
  · intro i
    fin_cases i
    · simp [generous_minmaxPayoff_zero]
    · simp [generous_minmaxPayoff_one]
      norm_num
  · intro h
    have h0 := h 0
    simp [generous, generousNash] at h0
    norm_num at h0

end MathlibExtTest.GameTheory.PayoffGeometry
