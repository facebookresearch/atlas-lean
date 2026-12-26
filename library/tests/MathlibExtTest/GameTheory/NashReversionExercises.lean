/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FriedmanFolkTheorem
import Mathlib.Tactic

/-! Week 13 course exercises on Nash reversion with a public lottery, checked as corollaries of
`MathlibExt.GameTheory.FriedmanFolkTheorem` against arbitrary behavior-strategy deviations.
All equilibrium and normalized-payoff conclusions below use `0 ≤ δ < 1`.

* E13.1: the prisoner's dilemma `(5, 3, 1, 0)` with a public lottery recommending `(C, C)` with
  probability `3/4` and `(D, C)` with probability `1/4`. The target is `(7/2, 9/4)`; the four
  incentive inequalities solve to `δ ≥ 4/9`, `δ ≥ 8/13`, always, and `δ ≥ 4/9`; Nash reversion
  is subgame perfect exactly when `8/13 ≤ δ`. At `δ = 1/2`, after `(C, C)`, player 2's one-time
  defection is worth `3` against `21/8` for conforming.
* E13.2: a 2×3 game in which `(D, R)` is the unique Nash equilibrium, mixed equilibria
  included. Player 1's minmax value is `0`, player 2's is `2`. The lottery `(U, L)`, `(D, L)`
  with probability `1/2` each has target `(9/2, 5/2)`. Substituting player 1's minmax payoff
  for the Nash punishment payoff would lower player 1's cutoff at `(U, L)` from `2/7` to `2/11`.
  Player 2 still needs `2/3`, so the two-draw profile's threshold remains `2/3`.
* E13.3: chicken. Going straight with probability `1/2` is a mixed equilibrium with payoff `2`.
  Reversion to it sustains `(3, 3)` exactly when `1/2 ≤ δ`. For the target `(7/2, 2)`, the
  stationary rule that draws `(S, S)` or `(G, S)` with a fresh fair coin each period, with
  reversion to the mixed equilibrium, is not subgame perfect for any `0 ≤ δ < 1`. This does not
  rule out other profiles with the same punishment: at `δ = 1/2` the time-dependent profile that
  plays `(G, S)` in the first period and `(S, S)` afterwards, reverting to the same mixed
  equilibrium after any deviation, is subgame perfect with payoff exactly `(7/2, 2)`.

Players `1` and `2` of the exercises are the indices `0` and `1` (E13.1, E13.3) or `false` and
`true` (E13.2).
-/

namespace MathlibExtTest.GameTheory.NashReversionExercises

open MathlibExt.GameTheory MathlibExt.GameTheory.MixedNashExistence
  MathlibExt.GameTheory.PublicLotteryRepeatedGame MathlibExt.GameTheory.FriedmanFolkTheorem
  Convexity

/-- The coin that shows `true` with probability `p`. -/
noncomputable def coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StdSimplex ℝ Bool :=
  StdSimplex.duple true false hp0 (sub_nonneg.mpr hp1) (by ring)

theorem coin_weights (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (coin p hp0 hp1).weights b = if b then p else 1 - p := by
  cases b <;> simp [coin, StdSimplex.duple]

theorem sum_profile_bool (f : (∀ _ : Fin 2, Bool) → ℝ) :
    ∑ a, f a = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  have he : ∀ x y : Bool, (piFinTwoEquiv fun _ => Bool).symm (x, y) = ![x, y] := by
    intro x y; ext j; fin_cases j <;> rfl
  simp only [Fintype.sum_bool, he]
  ring

/-- Player `i` plays `b` at the empty history and then follows `σ`. -/
noncomputable def deviateOnce {ι : Type*} {A : ι → Type*} {Ω : Type*}
    (σ : Profile A Ω) (i : ι) (b : A i) : History A Ω → Ω → StdSimplex ℝ (A i) :=
  fun h' ω' =>
    match h' with
    | [] => StdSimplex.single b
    | p :: t => σ i (p :: t) ω'

/-- **One-time deviation from Nash reversion.** For `0 ≤ δ < 1`, suppose player `i` plays
`b ≠ r ω i` after the first draw `ω` and then follows the profile. The expected normalized
payoff after that draw is `(1 - δ) * u_i(update (r ω) i b) + δ * e_i`. -/
theorem valueAfter_deviateOnce {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {Ω : Type*} [Fintype Ω] (G : StrategicGame ι A) (L : StdSimplex ℝ Ω)
    (r : Ω → ∀ i, A i) (α : ∀ i, StdSimplex ℝ (A i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (i : ι) (ω : Ω) (b : A i) (hb : b ≠ r ω i) :
    valueAfter G L δ (Function.update (nashReversionProfile r α) i
        (deviateOnce (nashReversionProfile r α) i b)) i [] ω =
      (1 - δ) * G.payoff i (Function.update (r ω) i b) + δ * expectedPayoff G.payoff α i := by
  set σ := nashReversionProfile r α with hσ
  set τ : History A Ω → Ω → StdSimplex ℝ (A i) := deviateOnce σ i b with hτdef
  have hlater : ∀ (e : History A Ω) (p : Ω × (∀ j, A j)) j ω',
      Function.update σ i τ j (e ++ [p]) ω' = σ j (e ++ [p]) ω' := by
    intro e p j ω'
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      cases e <;> rfl
    · rw [Function.update_of_ne hj]
  have hnext : ∀ a, value G L δ (Function.update σ i τ) i [(ω, a)] =
      promisedValue G L r α i [(ω, a)] := by
    intro a
    rw [value_congr G L δ i [(ω, a)] fun e j ω' => hlater e (ω, a) j ω']
    exact (value_nashReversionProfile G L r α hδ0 hδ1 i).1 _
  rw [valueAfter_eq_sum G L hδ0 hδ1]
  simp only [hnext]
  change oneShotValue G δ (Function.update σ i τ) i (promisedValue G L r α i) [] ω = _
  rw [oneShotValue_update_of_isCooperative G L r α δ i τ (isCooperative_nil r)]
  have hτ : τ [] ω = StdSimplex.single b := rfl
  rw [hτ, StdSimplex.weights_single, Finset.sum_eq_single b]
  · have hne : Function.update (r ω) i b ≠ r ω := by rwa [Ne, Function.update_eq_self_iff]
    simp [promisedValue, isCooperative_cons, isCooperative_nil, hne]
  · intro b' _ hb'
    rw [Finsupp.single_eq_of_ne hb', zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### E13.1 -/

section E131

/-- The prisoner's dilemma `(T, R, P, S) = (5, 3, 1, 0)`; `true` is defection (D). -/
def pd : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff := fun i σ =>
    match σ 0, σ 1 with
    | false, false => 3
    | false, true => if i = 0 then 0 else 5
    | true, false => if i = 0 then 5 else 0
    | true, true => 1
  strategy_nonempty := fun _ => inferInstance

/-- The public lottery: `true` (recommend `(C, C)`) with probability `3/4`. -/
noncomputable def lot : StdSimplex ℝ Bool := coin (3 / 4) (by norm_num) (by norm_num)

/-- `true ↦ (C, C)`, `false ↦ (D, C)`. -/
def rec : Bool → (∀ _ : Fin 2, Bool) := fun ω => if ω then ![false, false] else ![true, false]

/-- Mutual defection forever after a deviation. -/
noncomputable def defect : ∀ _ : Fin 2, StdSimplex ℝ Bool := fun _ => StdSimplex.single true

theorem pd_isNash_defect : pd.IsNash (fun _ => true) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;> cases t <;> simp [pd, h01, h10]

theorem pd_isMixedNash : IsMixedNash pd.payoff defect :=
  isMixedNash_single_of_isNash pd _ pd_isNash_defect

theorem pd_e (i : Fin 2) : expectedPayoff pd.payoff defect i = 1 := by
  change expectedPayoff pd.payoff (fun j => StdSimplex.single ((fun _ => true) j)) i = 1
  rw [expectedPayoff_single]
  fin_cases i <;> rfl

/-- Part 1: the target is `(7/2, 9/4)`, above `e = (1, 1)`. -/
theorem e131_target (i : Fin 2) : targetPayoff pd lot rec i = ![7 / 2, 9 / 4] i := by
  fin_cases i <;> simp [targetPayoff, lot, coin_weights, rec, pd] <;> norm_num

/-- Part 2: the incentive inequalities, one per player and recommendation, solved for `δ`. -/
theorem e131_inequalities (δ : ℝ) :
    ((1 - δ) * (pd.payoff 0 (Function.update (rec true) 0 true) - pd.payoff 0 (rec true)) ≤
        δ * (targetPayoff pd lot rec 0 - expectedPayoff pd.payoff defect 0) ↔ 4 / 9 ≤ δ) ∧
    ((1 - δ) * (pd.payoff 1 (Function.update (rec true) 1 true) - pd.payoff 1 (rec true)) ≤
        δ * (targetPayoff pd lot rec 1 - expectedPayoff pd.payoff defect 1) ↔ 8 / 13 ≤ δ) ∧
    ((1 - δ) * (pd.payoff 0 (Function.update (rec false) 0 false) - pd.payoff 0 (rec false)) ≤
        δ * (targetPayoff pd lot rec 0 - expectedPayoff pd.payoff defect 0) ↔ -4 ≤ δ) ∧
    ((1 - δ) * (pd.payoff 1 (Function.update (rec false) 1 true) - pd.payoff 1 (rec false)) ≤
        δ * (targetPayoff pd lot rec 1 - expectedPayoff pd.payoff defect 1) ↔ 4 / 9 ≤ δ) := by
  simp only [e131_target, pd_e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rec, pd] <;> constructor <;> intro h <;> norm_num at h ⊢ <;>
    linarith

/-- Part 3: for `0 ≤ δ < 1`, Nash reversion is subgame perfect exactly when `8/13 ≤ δ`. -/
theorem e131_isSubgamePerfect_iff (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect pd lot δ (nashReversionProfile rec defect) ↔ 8 / 13 ≤ δ := by
  rw [isSubgamePerfect_nashReversionProfile_iff _ _ _ _ pd_isMixedNash hδ0 hδ1]
  constructor
  · intro h
    exact (e131_inequalities δ).2.1.mp (h 1 true true (by simp [rec]))
  · intro hδ i ω b hb
    have h4 : (4 : ℝ) / 9 ≤ δ := le_trans (by norm_num) hδ
    fin_cases i <;> cases ω <;> cases b
    all_goals first
      | exact absurd rfl hb
      | exact (e131_inequalities δ).1.mpr h4
      | exact (e131_inequalities δ).2.1.mpr hδ
      | exact (e131_inequalities δ).2.2.1.mpr (by linarith)
      | exact (e131_inequalities δ).2.2.2.mpr h4

/-- The expected normalized payoff is exactly `(7/2, 9/4)` for every `0 ≤ δ < 1`. -/
theorem e131_value (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin 2) :
    value pd lot δ (nashReversionProfile rec defect) i [] = ![7 / 2, 9 / 4] i := by
  rw [value_nashReversionProfile_nil _ _ _ _ hδ0 hδ1, e131_target]

/-- Part 4: at `δ = 1/2`, after the draw `(C, C)`, player 2 conforming is worth `21/8`, while
defecting once and then following the profile is worth `3`. The last inequality checks `4/9 ≤ 1/2`,
player 1's cutoff from `e131_inequalities` at this draw. -/
theorem e131_deviation_half :
    valueAfter pd lot (1 / 2) (nashReversionProfile rec defect) 1 [] true = 21 / 8 ∧
      valueAfter pd lot (1 / 2) (Function.update (nashReversionProfile rec defect) 1
        (deviateOnce (nashReversionProfile rec defect) 1 true)) 1 [] true = 3 ∧
      (4 : ℝ) / 9 ≤ 1 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [(value_nashReversionProfile pd lot rec defect (by norm_num) (by norm_num) 1).2]
    simp only [promisedValueAfter, isCooperative_nil, ↓reduceIte]
    rw [e131_target]
    simp [rec, pd]; norm_num
  · rw [valueAfter_deviateOnce pd lot rec defect (by norm_num) (by norm_num) 1 true true
      (by simp [rec]), pd_e]
    simp [rec, pd]; norm_num

end E131

/-! ### E13.2 -/

section E132

/-- Action types: player 1 (`false`) has `U = 0`, `D = 1`; player 2 (`true`) has `L = 0`,
`R = 1`, `X = 2`. -/
abbrev Act : Bool → Type
  | false => Fin 2
  | true => Fin 3

instance instFintypeAct : ∀ b, Fintype (Act b)
  | false => inferInstanceAs (Fintype (Fin 2))
  | true => inferInstanceAs (Fintype (Fin 3))

instance instDecidableEqAct : ∀ b, DecidableEq (Act b)
  | false => inferInstanceAs (DecidableEq (Fin 2))
  | true => inferInstanceAs (DecidableEq (Fin 3))

/-- Player 1's actions `U` and `D`, player 2's actions `L`, `R` and `X`. -/
abbrev U : Act false := (0 : Fin 2)
abbrev D : Act false := (1 : Fin 2)
abbrev cL : Act true := (0 : Fin 3)
abbrev cR : Act true := (1 : Fin 3)
abbrev cX : Act true := (2 : Fin 3)

/-- The profile with player 1 playing `x` and player 2 playing `y`. -/
def prof (x : Act false) (y : Act true) : ∀ b, Act b
  | false => x
  | true => y

theorem prof_inj (x x' : Act false) (y y' : Act true) : prof x y = prof x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨congrFun h false, congrFun h true⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- Player 1's payoffs: rows `U, D`, columns `L, R, X`. -/
def u1 (x : Act false) (y : Act true) : ℝ := (![![4, 1, 0], ![5, 2, 0]] : Fin 2 → Fin 3 → ℝ) x y

/-- Player 2's payoffs. -/
def u2 (x : Act false) (y : Act true) : ℝ := (![![4, 5, 0], ![1, 2, 0]] : Fin 2 → Fin 3 → ℝ) x y

def g2 : StrategicGame Bool Act where
  payoff := fun b a => if b then u2 (a false) (a true) else u1 (a false) (a true)
  strategy_nonempty := fun b => by cases b; exacts [⟨(0 : Fin 2)⟩, ⟨(0 : Fin 3)⟩]

/-- Profiles of the 2×3 game are pairs. -/
def profEquiv : (∀ b, Act b) ≃ Fin 2 × Fin 3 where
  toFun a := (a false, a true)
  invFun p := prof p.1 p.2
  left_inv a := by funext b; cases b <;> rfl
  right_inv p := rfl

theorem sum_prof (f : (∀ b, Act b) → ℝ) :
    ∑ a, f a = ∑ x : Fin 2, ∑ y : Fin 3, f (prof x y) := by
  rw [← profEquiv.symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem update_false (a : ∀ b, Act b) (x : Act false) :
    Function.update a false x = prof x (a true) := by
  funext b; cases b <;> rfl

theorem update_true (a : ∀ b, Act b) (y : Act true) :
    Function.update a true y = prof (a false) y := by
  funext b; cases b <;> rfl

/-- The equilibrium `(D, R)`. -/
def dr : ∀ b, Act b := prof D cR

theorem g2_isNash_dr : g2.IsNash dr := by
  rw [StrategicGame.isNash_iff_update_le]
  intro b t
  cases b
  · rw [update_false]; change Fin 2 at t; fin_cases t <;> simp [g2, dr, prof, u1, D, cR]
  · rw [update_true]; change Fin 3 at t; fin_cases t <;> simp [g2, dr, prof, u2, D, cR]

theorem expected_g2 (α : ∀ b, StdSimplex ℝ (Act b)) (b : Bool) :
    expectedPayoff g2.payoff α b = ∑ x : Fin 2, ∑ y : Fin 3,
      (α false).weights x * (α true).weights y * g2.payoff b (prof x y) := by
  rw [expectedPayoff, sum_prof]
  simp only [Fintype.prod_bool]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [prof]
  ring

/-- Part 1: `(D, R)` is the unique Nash equilibrium of the stage game, mixed equilibria
included: a mixed profile is an equilibrium exactly when it is the point mass at `(D, R)`. -/
theorem e132_unique (α : ∀ b, StdSimplex ℝ (Act b)) :
    IsMixedNash g2.payoff α ↔ α = fun b => StdSimplex.single (dr b) := by
  constructor
  · intro hα
    have hpt : (α false).weights U + (α false).weights D = 1 := by
      have := (α false).total_of_fintype
      rwa [Fin.sum_univ_two] at this
    have hqt : (α true).weights cL + (α true).weights cR + (α true).weights cX = 1 := by
      have := (α true).total_of_fintype
      rwa [Fin.sum_univ_three] at this
    have hU0 : 0 ≤ (α false).weights U := (α false).weights_nonneg _
    have hD0 : 0 ≤ (α false).weights D := (α false).weights_nonneg _
    have hL0 : 0 ≤ (α true).weights cL := (α true).weights_nonneg _
    have hX0 : 0 ≤ (α true).weights cX := (α true).weights_nonneg _
    have sR : (StdSimplex.single (R := ℝ) cR).weights cL = 0 ∧
        (StdSimplex.single (R := ℝ) cR).weights cR = 1 ∧
        (StdSimplex.single (R := ℝ) cR).weights cX = 0 := by
      simp only [StdSimplex.weights_single]
      exact ⟨Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide)⟩
    have sD : (StdSimplex.single (R := ℝ) D).weights U = 0 ∧
        (StdSimplex.single (R := ℝ) D).weights D = 1 := by
      simp only [StdSimplex.weights_single]
      exact ⟨Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same⟩
    -- Player 2 compares her payoff with the pure action `R`:
    -- `5 pU + 2 pD ≤ pU (4 qL + 5 qR) + pD (qL + 2 qR)`.
    have h2 := hα true (StdSimplex.single cR)
    rw [expected_g2, expected_g2] at h2
    have hupd : Function.update α true (StdSimplex.single cR) false = α false :=
      Function.update_of_ne (by decide) _ _
    simp only [hupd, Function.update_self] at h2
    change ∑ x : Fin 2, ∑ y : Fin 3, _ ≤ ∑ x : Fin 2, ∑ y : Fin 3, _ at h2
    simp only [Fin.sum_univ_two, Fin.sum_univ_three] at h2
    change (α false).weights U * (StdSimplex.single cR).weights cL * g2.payoff true (prof U cL) +
        (α false).weights U * (StdSimplex.single cR).weights cR * g2.payoff true (prof U cR) +
        (α false).weights U * (StdSimplex.single cR).weights cX * g2.payoff true (prof U cX) +
        ((α false).weights D * (StdSimplex.single cR).weights cL * g2.payoff true (prof D cL) +
        (α false).weights D * (StdSimplex.single cR).weights cR * g2.payoff true (prof D cR) +
        (α false).weights D * (StdSimplex.single cR).weights cX * g2.payoff true (prof D cX)) ≤
      (α false).weights U * (α true).weights cL * g2.payoff true (prof U cL) +
        (α false).weights U * (α true).weights cR * g2.payoff true (prof U cR) +
        (α false).weights U * (α true).weights cX * g2.payoff true (prof U cX) +
        ((α false).weights D * (α true).weights cL * g2.payoff true (prof D cL) +
        (α false).weights D * (α true).weights cR * g2.payoff true (prof D cR) +
        (α false).weights D * (α true).weights cX * g2.payoff true (prof D cX)) at h2
    have p2 : g2.payoff true (prof U cL) = 4 ∧ g2.payoff true (prof U cR) = 5 ∧
        g2.payoff true (prof U cX) = 0 ∧ g2.payoff true (prof D cL) = 1 ∧
        g2.payoff true (prof D cR) = 2 ∧ g2.payoff true (prof D cX) = 0 := by
      simp [g2, prof, u2, U, D, cL, cR, cX]
    simp only [sR.1, sR.2.1, sR.2.2, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2.1, p2.2.2.2.2] at h2
    have hR' : (α true).weights cR = 1 - (α true).weights cL - (α true).weights cX := by linarith
    have hD' : (α false).weights D = 1 - (α false).weights U := by linarith
    simp only [hR', hD'] at h2
    have hL : (α true).weights cL = 0 :=
      le_antisymm (by nlinarith [mul_nonneg hU0 hX0, mul_nonneg hU0 hL0]) hL0
    have hX : (α true).weights cX = 0 :=
      le_antisymm (by nlinarith [mul_nonneg hU0 hX0, mul_nonneg hU0 hL0]) hX0
    have hR : (α true).weights cR = 1 := by linarith
    -- Player 1 compares her payoff with the pure action `D`: `2 ≤ pU + 2 pD`.
    have h1 := hα false (StdSimplex.single D)
    rw [expected_g2, expected_g2] at h1
    have hupd1 : Function.update α false (StdSimplex.single D) true = α true :=
      Function.update_of_ne (by decide) _ _
    simp only [hupd1, Function.update_self] at h1
    change ∑ x : Fin 2, ∑ y : Fin 3, _ ≤ ∑ x : Fin 2, ∑ y : Fin 3, _ at h1
    simp only [Fin.sum_univ_two, Fin.sum_univ_three] at h1
    change (StdSimplex.single D).weights U * (α true).weights cL * g2.payoff false (prof U cL) +
        (StdSimplex.single D).weights U * (α true).weights cR * g2.payoff false (prof U cR) +
        (StdSimplex.single D).weights U * (α true).weights cX * g2.payoff false (prof U cX) +
        ((StdSimplex.single D).weights D * (α true).weights cL * g2.payoff false (prof D cL) +
        (StdSimplex.single D).weights D * (α true).weights cR * g2.payoff false (prof D cR) +
        (StdSimplex.single D).weights D * (α true).weights cX * g2.payoff false (prof D cX)) ≤
      (α false).weights U * (α true).weights cL * g2.payoff false (prof U cL) +
        (α false).weights U * (α true).weights cR * g2.payoff false (prof U cR) +
        (α false).weights U * (α true).weights cX * g2.payoff false (prof U cX) +
        ((α false).weights D * (α true).weights cL * g2.payoff false (prof D cL) +
        (α false).weights D * (α true).weights cR * g2.payoff false (prof D cR) +
        (α false).weights D * (α true).weights cX * g2.payoff false (prof D cX)) at h1
    have p1 : g2.payoff false (prof U cR) = 1 ∧ g2.payoff false (prof D cR) = 2 := by
      simp [g2, prof, u1, U, D, cR]
    simp only [sD.1, sD.2, hL, hR, hX, p1.1, p1.2] at h1
    have hU : (α false).weights U = 0 := le_antisymm (by linarith) hU0
    have hD : (α false).weights D = 1 := by linarith
    funext b
    cases b
    · ext x
      change Fin 2 at x
      fin_cases x
      · exact hU.trans (Finsupp.single_eq_of_ne (by decide)).symm
      · exact hD.trans Finsupp.single_eq_same.symm
    · ext y
      change Fin 3 at y
      fin_cases y
      · exact hL.trans (Finsupp.single_eq_of_ne (by decide)).symm
      · exact hR.trans Finsupp.single_eq_same.symm
      · exact hX.trans (Finsupp.single_eq_of_ne (by decide)).symm
  · rintro rfl
    exact isMixedNash_single_of_isNash g2 dr g2_isNash_dr

/-- The point-mass equilibrium `(D, R)`. -/
noncomputable def drMixed : ∀ b, StdSimplex ℝ (Act b) := fun b => StdSimplex.single (dr b)

theorem drMixed_isMixedNash : IsMixedNash g2.payoff drMixed :=
  isMixedNash_single_of_isNash g2 dr g2_isNash_dr

theorem e132_e (b : Bool) : expectedPayoff g2.payoff drMixed b = 2 := by
  change expectedPayoff g2.payoff (fun b => StdSimplex.single (dr b)) b = 2
  rw [expectedPayoff_single]
  cases b <;> rfl

/-- Part 2 (player 1): by playing `X`, player 2 holds player 1 to `0`, and since all of player
1's payoffs are nonnegative no opponent mixture holds her below `0`. Her minmax value is `0`,
below her equilibrium payoff `2`. -/
theorem e132_minmax_one :
    (∀ x : Act false, g2.payoff false (prof x cX) ≤ 0) ∧
      (∀ q : StdSimplex ℝ (Act true), ∃ x : Act false,
        0 ≤ ∑ y, q.weights y * g2.payoff false (prof x y)) := by
  refine ⟨fun x => ?_, fun q => ⟨U, ?_⟩⟩
  · change Fin 2 at x; fin_cases x <;> simp [g2, prof, u1, cX]
  · refine Finset.sum_nonneg fun y _ => mul_nonneg (q.weights_nonneg y) ?_
    change Fin 3 at y; fin_cases y <;> simp [g2, prof, u1, U]

/-- Part 2 (player 2): by playing `D`, player 1 holds player 2 to `2`; against any mixture of
player 1 with weight `p` on `U`, player 2's action `R` gives `2 + 3p ≥ 2`. Her minmax value is
`2`, equal to her equilibrium payoff. -/
theorem e132_minmax_two :
    (∀ y : Act true, g2.payoff true (prof D y) ≤ 2) ∧
      (∀ p : StdSimplex ℝ (Act false),
        ∑ x, p.weights x * g2.payoff true (prof x cR) = 2 + 3 * p.weights U ∧
          2 ≤ ∑ x, p.weights x * g2.payoff true (prof x cR)) := by
  refine ⟨fun y => ?_, fun p => ?_⟩
  · change Fin 3 at y; fin_cases y <;> simp [g2, prof, u2, D]
  have hpt : p.weights U + p.weights D = 1 := by
    rw [← Fin.sum_univ_two (fun x : Fin 2 => p.weights x)]; exact p.total_of_fintype
  have h : ∑ x, p.weights x * g2.payoff true (prof x cR) = 2 + 3 * p.weights U := by
    change ∑ x : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    change p.weights U * _ + p.weights D * _ = _
    simp [g2, prof, u2, U, D, cR]; linarith
  exact ⟨h, by rw [h]; linarith [p.weights_nonneg U]⟩

/-- The lottery of the exercise, with two draws: `true ↦ (U, L)`, `false ↦ (D, L)`,
probability `1/2` each. -/
noncomputable def lot2 : StdSimplex ℝ Bool := coin (1 / 2) (by norm_num) (by norm_num)

def rec2 : Bool → ∀ b, Act b := fun ω => if ω then prof U cL else prof D cL

/-- Part 3: the target is `(9/2, 5/2)`. -/
theorem e132_target :
    targetPayoff g2 lot2 rec2 false = 9 / 2 ∧ targetPayoff g2 lot2 rec2 true = 5 / 2 := by
  constructor <;> simp [targetPayoff, lot2, coin_weights, rec2, g2, prof, u1, u2, U, D, cL] <;>
    norm_num

/-- Part 3: for `0 ≤ δ < 1`, Nash reversion to `(D, R)` with the two-draw lottery is subgame
perfect exactly when `2/3 ≤ δ`. -/
theorem e132_isSubgamePerfect_iff (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect g2 lot2 δ (nashReversionProfile rec2 drMixed) ↔ 2 / 3 ≤ δ := by
  rw [isSubgamePerfect_nashReversionProfile_iff _ _ _ _ drMixed_isMixedNash hδ0 hδ1]
  obtain ⟨t1, t2⟩ := e132_target
  constructor
  · intro h
    have := h true true cR (by simp [rec2, prof, cR, cL])
    rw [t2, e132_e, update_true] at this
    simp [rec2, prof, g2, u2, U, cR, cL] at this
    linarith
  · intro hδ b ω c hc
    rw [e132_e]
    cases b
    · rw [t1, update_false]
      change Fin 2 at c
      cases ω <;> fin_cases c <;> simp_all [rec2, prof, g2, u1, U, D, cL] <;> nlinarith
    · rw [t2, update_true]
      change Fin 3 at c
      cases ω <;> fin_cases c <;> simp_all [rec2, prof, g2, u2, U, D, cL] <;> nlinarith

/-- Part 4: with player 1's minmax value `0` in place of `e₁ = 2`, her inequality at `(U, L)`
would read `1 - δ ≤ (9/2) δ`, that is `2/11 ≤ δ`; her actual inequality needs `2/7 ≤ δ`. At
`δ = 1/4` the first holds, the second fails, and the profile is not subgame perfect. -/
theorem e132_minmax_threshold_wrong :
    (∀ δ : ℝ, (1 - δ) * 1 ≤ δ * (9 / 2 - 0) ↔ 2 / 11 ≤ δ) ∧
    (∀ δ : ℝ, (1 - δ) * (g2.payoff false (Function.update (rec2 true) false D) -
        g2.payoff false (rec2 true)) ≤ δ * (targetPayoff g2 lot2 rec2 false -
          expectedPayoff g2.payoff drMixed false) ↔ 2 / 7 ≤ δ) ∧
    ¬ IsSubgamePerfect g2 lot2 (1 / 4) (nashReversionProfile rec2 drMixed) := by
  refine ⟨fun δ => by constructor <;> intro h <;> linarith, fun δ => ?_, fun h => ?_⟩
  · rw [e132_target.1, e132_e, update_false]
    simp [rec2, prof, g2, u1, U, D, cL]
    constructor <;> intro h <;> linarith
  · have := incentive_of_isSubgamePerfect g2 lot2 rec2 _ (by norm_num) (by norm_num) h false
      true D (by simp [rec2, prof, U, D])
    rw [e132_target.1, e132_e, update_false] at this
    simp [rec2, prof, g2, u1, U, D, cL] at this
    linarith

/-- The same lottery as a law on all six profiles, recommending each profile it draws
(`r = id`): mass `1/2` on `(U, L)` and on `(D, L)`, zero elsewhere. -/
noncomputable def lot6 : StdSimplex ℝ (∀ b, Act b) :=
  StdSimplex.duple (prof U cL) (prof D cL) (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The `2/3` threshold belongs to the two-draw device.** With the six-outcome device the
target is the same `(9/2, 5/2)`, but the zero-probability draw `(U, X)` also starts a subgame,
where player 2 gains `5` by switching to `R`: that inequality needs `10/11 ≤ δ`, and at
`δ = 2/3`, where the two-draw profile is subgame perfect, the six-outcome profile is not. -/
theorem e132_six_outcome_device :
    targetPayoff g2 lot6 id false = 9 / 2 ∧ targetPayoff g2 lot6 id true = 5 / 2 ∧
    (∀ δ : ℝ, (1 - δ) * (g2.payoff true (Function.update (prof U cX) true cR) -
        g2.payoff true (prof U cX)) ≤ δ * (5 / 2 - 2) ↔ 10 / 11 ≤ δ) ∧
    IsSubgamePerfect g2 lot2 (2 / 3) (nashReversionProfile rec2 drMixed) ∧
    ¬ IsSubgamePerfect g2 lot6 (2 / 3) (nashReversionProfile id drMixed) := by
  have hw : ∀ x y, lot6.weights (prof x y) =
      (if prof U cL = prof x y then 1 / 2 else 0) +
        (if prof D cL = prof x y then 1 / 2 else 0) := by
    intro x y
    simp [lot6, StdSimplex.duple, Finsupp.single_apply, eq_comm]
  have t1 : targetPayoff g2 lot6 id false = 9 / 2 := by
    rw [targetPayoff, sum_prof]
    simp only [hw, prof_inj, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [g2, prof, u1, U, D, cL]; norm_num
  have t2 : targetPayoff g2 lot6 id true = 5 / 2 := by
    rw [targetPayoff, sum_prof]
    simp only [hw, prof_inj, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [g2, prof, u2, U, D, cL]; norm_num
  refine ⟨t1, t2, fun δ => ?_, (e132_isSubgamePerfect_iff (2 / 3) (by norm_num)
    (by norm_num)).mpr le_rfl, fun h => ?_⟩
  · rw [update_true]
    simp [prof, g2, u2, U, cR, cX]
    constructor <;> intro h <;> linarith
  · have := incentive_of_isSubgamePerfect g2 lot6 id _ (by norm_num) (by norm_num) h true
      (prof U cX) cR (by simp [prof, cR, cX])
    rw [t2, e132_e, update_true] at this
    simp [prof, g2, u2, U, cR, cX] at this
    linarith

end E132

/-! ### E13.3 -/

section E133

/-- Chicken; `true` is going straight (G), `false` is swerving (S). -/
def chicken : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff := fun i σ =>
    match σ 0, σ 1 with
    | false, false => 3
    | false, true => if i = 0 then 1 else 4
    | true, false => if i = 0 then 4 else 1
    | true, true => 0
  strategy_nonempty := fun _ => inferInstance

/-- Each player goes straight with probability `1/2`, drawn privately and independently. -/
noncomputable def half : ∀ _ : Fin 2, StdSimplex ℝ Bool :=
  fun _ => coin (1 / 2) (by norm_num) (by norm_num)

/-- Part 1: the mixed equilibrium pays `2` to each player. -/
theorem e133_e (i : Fin 2) : expectedPayoff chicken.payoff half i = 2 := by
  rw [expectedPayoff, sum_profile_bool]
  fin_cases i <;> simp [Fin.prod_univ_two, half, coin_weights, chicken] <;> norm_num

/-- Part 1: going straight with probability `1/2` is a mixed equilibrium: no unilateral mixed action
pays more than the equilibrium payoff `2`. -/
theorem e133_isMixedNash : IsMixedNash chicken.payoff half := by
  intro i τ
  have ht := τ.total_of_fintype
  rw [Fintype.sum_bool] at ht
  rw [e133_e, expectedPayoff, sum_profile_bool]
  fin_cases i <;>
    simp [Fin.prod_univ_two, half, coin_weights, chicken, Function.update_apply] <;>
    linarith

/-- The fair public coin used for both recommendation rules in E13.3. -/
noncomputable def lot3 : StdSimplex ℝ Bool := coin (1 / 2) (by norm_num) (by norm_num)

/-- This rule always recommends `(S, S)`, regardless of the draw. -/
def recSS : Bool → (∀ _ : Fin 2, Bool) := fun _ => ![false, false]

/-- Part 2: for `0 ≤ δ < 1`, reversion to the mixed equilibrium sustains `(3, 3)` exactly
when `1/2 ≤ δ`. -/
theorem e133_isSubgamePerfect_iff (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect chicken lot3 δ (nashReversionProfile recSS half) ↔ 1 / 2 ≤ δ := by
  rw [isSubgamePerfect_nashReversionProfile_iff _ _ _ _ e133_isMixedNash hδ0 hδ1]
  have ht : ∀ i, targetPayoff chicken lot3 recSS i = 3 := by
    intro i; fin_cases i <;> simp [targetPayoff, recSS, chicken, lot3, coin_weights] <;> norm_num
  constructor
  · intro h
    have := h 0 true true (by simp [recSS])
    rw [ht, e133_e] at this
    simp [recSS, chicken] at this
    linarith
  · intro hδ i ω b hb
    rw [ht, e133_e]
    fin_cases i <;> cases b <;> simp_all [recSS, chicken] <;> linarith

theorem e133_value (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin 2) :
    value chicken lot3 δ (nashReversionProfile recSS half) i [] = 3 := by
  rw [value_nashReversionProfile_nil _ _ _ _ hδ0 hδ1]
  fin_cases i <;> simp [targetPayoff, recSS, chicken, lot3, coin_weights] <;> norm_num

/-- A second recommendation rule for `lot3`: `true ↦ (S, S)`, `false ↦ (G, S)`. -/
def recSSGS : Bool → (∀ _ : Fin 2, Bool) := fun ω => if ω then ![false, false] else ![true, false]

/-- Part 4: with the fresh fair-coin rule `recSSGS`, the target `(7/2, 2)` has `x₂ = e₂ = 2`.
At `(G, S)` player 2 conforms (going straight would give `0 < 1`), but at `(S, S)` she gains `1`
and her continuation payoff stays `2` whether or not she deviates, so this stationary
Nash-reversion profile is not subgame perfect for any `0 ≤ δ < 1`. The statement is about this
rule only: `e133_timeDependent` gives a subgame perfect profile with the same target and the
same punishment at `δ = 1/2` (`e133_not_every_profile`). -/
theorem e133_not_sustained (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    targetPayoff chicken lot3 recSSGS 0 = 7 / 2 ∧ targetPayoff chicken lot3 recSSGS 1 = 2 ∧
      chicken.payoff 1 (Function.update (recSSGS false) 1 true) <
        chicken.payoff 1 (recSSGS false) ∧
      ¬ IsSubgamePerfect chicken lot3 δ (nashReversionProfile recSSGS half) := by
  have t0 : targetPayoff chicken lot3 recSSGS 0 = 7 / 2 := by
    simp [targetPayoff, lot3, coin_weights, recSSGS, chicken]; norm_num
  have t1 : targetPayoff chicken lot3 recSSGS 1 = 2 := by
    simp [targetPayoff, lot3, coin_weights, recSSGS, chicken]; norm_num
  refine ⟨t0, t1, by simp [recSSGS, chicken], fun h => ?_⟩
  have := incentive_of_isSubgamePerfect chicken lot3 recSSGS half hδ0 hδ1 h 1 true true
    (by simp [recSSGS])
  rw [t1, e133_e] at this
  simp [recSSGS, chicken] at this
  linarith

/-! #### A time-dependent profile with the same target -/

/-- The recommendation for the period that follows the history `h`: `(G, S)` in the first
period, `(S, S)` afterwards. -/
def recAt (h : History (fun _ : Fin 2 => Bool) Bool) : ∀ _ : Fin 2, Bool :=
  if h = [] then ![true, false] else ![false, false]

/-- Every past period followed its recommendation. -/
def OnPath : History (fun _ : Fin 2 => Bool) Bool → Prop
  | [] => True
  | p :: t => OnPath t ∧ p.2 = recAt t

/-- Play the period's recommendation on the path and the mixed equilibrium `half` after any
deviation. -/
noncomputable def timeProfile : Profile (fun _ : Fin 2 => Bool) Bool :=
  fun i h _ => by classical exact if OnPath h then StdSimplex.single (recAt h i) else half i

/-- Candidate values at `δ = 1/2`: `(1/2) u(G, S) + (1/2) 3` at the start, `3` later on the
path, and the mixed-equilibrium payoff `2` after a deviation. -/
noncomputable def timeValue (i : Fin 2) (h : History (fun _ : Fin 2 => Bool) Bool) : ℝ := by
  classical exact
    if OnPath h then (if h = [] then 1 / 2 * chicken.payoff i ![true, false] + 1 / 2 * 3 else 3)
    else 2

theorem onPath_cons (ω : Bool) (a : ∀ _ : Fin 2, Bool) (h : History (fun _ : Fin 2 => Bool) Bool) :
    OnPath ((ω, a) :: h) ↔ OnPath h ∧ a = recAt h := Iff.rfl

theorem timeProfile_on {h : History (fun _ : Fin 2 => Bool) Bool} (hp : OnPath h) (i : Fin 2)
    (ω : Bool) : timeProfile i h ω = StdSimplex.single (recAt h i) := by
  simp [timeProfile, hp]

theorem timeProfile_off {h : History (fun _ : Fin 2 => Bool) Bool} (hp : ¬ OnPath h) (i : Fin 2)
    (ω : Bool) : timeProfile i h ω = half i := by
  simp [timeProfile, hp]

theorem timeValue_on_nil (i : Fin 2) :
    timeValue i [] = 1 / 2 * chicken.payoff i ![true, false] + 1 / 2 * 3 := by
  simp [timeValue, OnPath]

theorem timeValue_on_cons {h : History (fun _ : Fin 2 => Bool) Bool} (hp : OnPath h)
    (hne : h ≠ []) (i : Fin 2) : timeValue i h = 3 := by
  simp [timeValue, hp, hne]

theorem timeValue_off {h : History (fun _ : Fin 2 => Bool) Bool} (hp : ¬ OnPath h) (i : Fin 2) :
    timeValue i h = 2 := by
  simp [timeValue, hp]

/-- One period of `update timeProfile i τ` against the candidate values on the path: the other
player follows the recommendation, so only player `i`'s own draw `b` matters. -/
theorem oneShot_on {h : History (fun _ : Fin 2 => Bool) Bool} (hp : OnPath h) (i : Fin 2)
    (τ : History (fun _ : Fin 2 => Bool) Bool → Bool → StdSimplex ℝ Bool) (ω : Bool) :
    oneShotValue chicken (1 / 2) (Function.update timeProfile i τ) i (timeValue i) h ω =
      ∑ b, (τ h ω).weights b * ((1 - 1 / 2) * chicken.payoff i (Function.update (recAt h) i b) +
        1 / 2 * timeValue i ((ω, Function.update (recAt h) i b) :: h)) := by
  unfold oneShotValue actionProb
  rw [sum_prod_weights_eq_sum_update (fun j => Function.update timeProfile i τ j h ω) (recAt h) i
    fun j hj => by rw [Function.update_of_ne hj, timeProfile_on hp]]
  simp only [Function.update_self]

/-- One period of `update timeProfile i τ` after a deviation: the other player draws from the
mixed equilibrium and play stays off the path. -/
theorem oneShot_off {h : History (fun _ : Fin 2 => Bool) Bool} (hp : ¬ OnPath h) (i : Fin 2)
    (τ : History (fun _ : Fin 2 => Bool) Bool → Bool → StdSimplex ℝ Bool) (ω : Bool) :
    oneShotValue chicken (1 / 2) (Function.update timeProfile i τ) i (timeValue i) h ω =
      (1 - 1 / 2) * expectedPayoff chicken.payoff (Function.update half i (τ h ω)) i +
        1 / 2 * 2 := by
  have hprof : ∀ j, Function.update timeProfile i τ j h ω = Function.update half i (τ h ω) j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, timeProfile_off hp]
  have hnext : ∀ a, timeValue i ((ω, a) :: h) = 2 := fun a =>
    timeValue_off (fun h' => hp ((onPath_cons ω a h).mp h').1) i
  unfold oneShotValue actionProb expectedPayoff
  simp only [hprof, hnext, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [← Finset.sum_mul]
    have := sum_actionProb (fun j _ _ => Function.update half i (τ h ω) j) h ω
    unfold actionProb at this
    rw [this, one_mul]

/-- **The target `(7/2, 2)` with the same punishment, at `δ = 1/2`.** The time-dependent profile
`timeProfile` (`(G, S)` once, then `(S, S)`, reverting to the mixed equilibrium `half` after
any deviation) is subgame perfect against arbitrary behavior-strategy deviations, and its
expected normalized payoff is exactly `(7/2, 2)`, the target that the stationary rule `recSSGS`
cannot sustain. -/
theorem e133_timeDependent :
    IsSubgamePerfect chicken lot3 (1 / 2) timeProfile ∧
      value chicken lot3 (1 / 2) timeProfile 0 [] = 7 / 2 ∧
      value chicken lot3 (1 / 2) timeProfile 1 [] = 2 := by
  have hvq : ∀ i h, ∑ ω, lot3.weights ω * timeValue i h = timeValue i h :=
    fun i h => sum_mul_const lot3.total_of_fintype _
  have hB : ∀ i h, |timeValue i h| ≤ 4 := by
    intro i h
    unfold timeValue
    split_ifs
    · fin_cases i <;> simp [chicken] <;> norm_num [abs_of_nonneg]
    · norm_num
    · norm_num
  have hdev : ∀ i (τ : History (fun _ : Fin 2 => Bool) Bool → Bool → StdSimplex ℝ Bool) h ω,
      oneShotValue chicken (1 / 2) (Function.update timeProfile i τ) i (timeValue i) h ω ≤
        timeValue i h := by
    intro i τ h ω
    by_cases hp : OnPath h
    · rw [oneShot_on hp]
      refine sum_mul_le_of_le (fun b => (τ h ω).weights_nonneg b) (τ h ω).total_of_fintype
        fun b => ?_
      by_cases hb : b = recAt h i
      · have hnext : OnPath ((ω, Function.update (recAt h) i b) :: h) := by
          rw [onPath_cons, hb, Function.update_eq_self]; exact ⟨hp, rfl⟩
        rw [timeValue_on_cons hnext (List.cons_ne_nil _ _), hb, Function.update_eq_self]
        by_cases hn : h = []
        · subst hn
          rw [timeValue_on_nil, show recAt [] = ![true, false] from rfl]
          linarith
        · rw [timeValue_on_cons hp hn]; fin_cases i <;> simp [recAt, hn, chicken] <;> norm_num
      · have hoff : ¬ OnPath ((ω, Function.update (recAt h) i b) :: h) := by
          rw [onPath_cons]
          rintro ⟨-, he⟩
          exact hb (by rw [← he, Function.update_self])
        rw [timeValue_off hoff]
        by_cases hn : h = []
        · subst hn
          rw [timeValue_on_nil]
          fin_cases i <;> cases b <;> simp_all [recAt, chicken] <;> norm_num
        · rw [timeValue_on_cons hp hn]
          fin_cases i <;> cases b <;> simp_all [recAt, chicken] <;> norm_num
    · rw [oneShot_off hp, timeValue_off hp]
      linarith [e133_isMixedNash i (τ h ω), e133_e i]
  have heq : ∀ i h ω,
      oneShotValue chicken (1 / 2) timeProfile i (timeValue i) h ω = timeValue i h := by
    intro i h ω
    apply le_antisymm
    · simpa only [Function.update_eq_self] using hdev i (timeProfile i) h ω
    · by_cases hp : OnPath h
      · have hs := oneShot_on hp i (timeProfile i) ω
        rw [Function.update_eq_self] at hs
        rw [hs, timeProfile_on hp, Finset.sum_eq_single (recAt h i)]
        · have hnext : OnPath ((ω, recAt h) :: h) := ⟨hp, rfl⟩
          simp only [StdSimplex.weights_single, Finsupp.single_eq_same, one_mul,
            Function.update_eq_self, timeValue_on_cons hnext (List.cons_ne_nil _ _)]
          by_cases hn : h = []
          · subst hn
            rw [timeValue_on_nil, show recAt [] = ![true, false] from rfl]
            linarith
          · rw [timeValue_on_cons hp hn]; fin_cases i <;> simp [recAt, hn, chicken] <;> norm_num
        · intro b _ hb
          rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne hb, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hs := oneShot_off hp i (timeProfile i) ω
        rw [Function.update_eq_self, timeProfile_off hp, Function.update_eq_self, e133_e] at hs
        rw [hs, timeValue_off hp]; norm_num
  obtain ⟨hspe, hval⟩ := isSubgamePerfect_of_oneShot chicken lot3 (by norm_num) (by norm_num)
    timeProfile timeValue (fun i h _ => timeValue i h) (fun _ => 4) hvq hB heq hdev
  refine ⟨hspe, ?_, ?_⟩
  · rw [hval, timeValue_on_nil]; simp [chicken]; norm_num
  · rw [hval, timeValue_on_nil]; simp [chicken]; norm_num

/-- The reading of part 4 that covers every profile is false: it is not the case that every
profile with expected normalized payoff `(7/2, 2)` at `δ = 1/2` fails to be subgame perfect. -/
theorem e133_not_every_profile :
    ¬ ∀ ρ : Profile (fun _ : Fin 2 => Bool) Bool,
      value chicken lot3 (1 / 2) ρ 0 [] = 7 / 2 → value chicken lot3 (1 / 2) ρ 1 [] = 2 →
        ¬ IsSubgamePerfect chicken lot3 (1 / 2) ρ :=
  fun h => h timeProfile e133_timeDependent.2.1 e133_timeDependent.2.2 e133_timeDependent.1

end E133

end MathlibExtTest.GameTheory.NashReversionExercises
