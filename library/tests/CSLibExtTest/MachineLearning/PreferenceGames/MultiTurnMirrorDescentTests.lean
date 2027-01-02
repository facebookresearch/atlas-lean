/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.MultiTurnMirrorDescent
import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Tactic

/-!
# Self-play mirror descent in a multi-turn preference game: tests

The items are stated for `α > 0` and a reference policy with full support.

* One turn: the rate `2 D² / (α² (t + 1))` when `|P - 1/2| ≤ D/2`, whatever the reference
  policy.
* The game of one turn whose final state is the action: its regularized preference is the one of
  `RegularizedNash`, and the equilibrium given by `exists_nashEquilibrium` is an equilibrium in
  the sense used here, so that the hypothesis of the theorem can be met.
* An indifferent preference `P ≡ 1/2`: the reference policy is an equilibrium and the iterates
  never leave it.
-/

namespace CSLibExtTest.MachineLearning.PreferenceGames.MultiTurnMirrorDescentTests

open Finset Cslib.MachineLearning.PreferenceGame.MultiTurn

variable {S Y : Type*} [Fintype S] [Fintype Y]

/-- For `α > 0`, a full-support reference policy, one turn and `|P - 1/2| ≤ D/2`, the divergence of
an equilibrium from the iterate `t ≥ 1` is at most `2 D² / (α² (t + 1))`. -/
theorem divergence_mtpo_le_of_horizon_eq_one (G : Game S Y) (hG : G.horizon = 1) {α : ℝ}
    (hα : 0 < α) {μ : ℕ → S → Y → ℝ} (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) {m : ℝ}
    (hm : 0 < m) (hmμ : ∀ h < G.horizon, ∀ x y, m ≤ μ h x y) {D : ℝ}
    (hD : ∀ x x', |G.pref x x' - 1 / 2| ≤ D / 2) {σ : ℕ → S → Y → ℝ}
    (hσ : IsEquilibrium G α μ σ) {t : ℕ} (ht : 1 ≤ t) :
    divergence G σ (mtpo G α μ t) ≤ 2 * D ^ 2 / (α ^ 2 * ((t : ℝ) + 1)) := by
  have := (divergence_mtpo_le G hα hμ1 hμ hm hmμ hD).2.2.1 σ hσ t ht
  simpa [hG] using this

/-- The policy that plays the probability mass function `p` at every turn and state. -/
noncomputable def toPolicy (p : PMF Y) : ℕ → Y → Y → ℝ := fun _ _ y ↦ (p y).toReal

theorem isPolicy_toPolicy (p : PMF Y) : IsPolicy (toPolicy p) := by
  refine ⟨fun _ _ _ ↦ ENNReal.toReal_nonneg, fun _ _ ↦ ?_⟩
  simp only [toPolicy]
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ ↦ p.apply_ne_top y, h, ENNReal.toReal_one]

variable [DecidableEq Y]

/-- The game of one turn whose final state is the action, started from `y₀`. -/
def oneTurn (P : Y → Y → ℝ) (hP : ∀ y y', P y y' + P y' y = 1) (y₀ : Y) : Game Y Y where
  horizon := 1
  init x := if x = y₀ then 1 else 0
  trans _ _ y x' := if x' = y then 1 else 0
  pref := P
  init_nonneg x := by split_ifs <;> norm_num
  sum_init := by simp
  trans_nonneg _ _ y x' := by split_ifs <;> norm_num
  sum_trans _ _ y := by simp
  pref_add := hP

variable {P : Y → Y → ℝ} {hP : ∀ y y', P y y' + P y' y = 1} {y₀ : Y}

/-- The final law of a policy is its action law at `y₀`. -/
theorem stateLaw_oneTurn (π : ℕ → Y → Y → ℝ) :
    stateLaw (oneTurn P hP y₀) π 1 = π 0 y₀ := by
  funext x'
  simp [stateLaw, oneTurn, ite_mul]

/-- The regularized preference of the one-turn game. -/
theorem regularizedPreference_oneTurn (α : ℝ) (μ π π' : ℕ → Y → Y → ℝ) :
    regularizedPreference (oneTurn P hP y₀) α μ π π' =
      ∑ y, ∑ y', π 0 y₀ y * π' 0 y₀ y' * P y y' - α * kl (π 0 y₀) (μ 0 y₀) +
        α * kl (π' 0 y₀) (μ 0 y₀) := by
  have hdiv : ∀ σ : ℕ → Y → Y → ℝ, divergence (oneTurn P hP y₀) σ μ = kl (σ 0 y₀) (μ 0 y₀) :=
    fun σ ↦ by simp [divergence, oneTurn, stateLaw, ite_mul]
  have hpref : preference (oneTurn P hP y₀) π π' =
      ∑ y, ∑ y', π 0 y₀ y * π' 0 y₀ y' * P y y' := by
    simp only [preference, prefAgainst, show (oneTurn P hP y₀).horizon = 1 from rfl,
      stateLaw_oneTurn, mul_sum]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ by simp [oneTurn]; ring
  rw [regularizedPreference, hdiv, hdiv, hpref]

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- For one turn and a full-support reference policy, the regularized preference is the one of
`RegularizedNash`. -/
theorem regularizedPreference_oneTurn_eq {α : ℝ} {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (p p' : PMF Y) :
    regularizedPreference (oneTurn P hP y₀) α (toPolicy μ) (toPolicy p) (toPolicy p') =
      Cslib.MachineLearning.PreferenceGame.regularizedPreference P μ α p p' := by
  rw [regularizedPreference_oneTurn, Cslib.MachineLearning.PreferenceGame.regularizedPreference,
    InformationTheory.toReal_klDiv_toMeasure fun a h ↦ absurd h (hμ a),
    InformationTheory.toReal_klDiv_toMeasure fun a h ↦ absurd h (hμ a)]
  simp only [Cslib.MachineLearning.PreferenceGame.preference,
    Cslib.MachineLearning.PreferenceGame.preferenceAgainst, toPolicy, kl,
    MathlibExt.GameTheory.RegularizedReplicator.relEntropy, mul_sum]
  congr 2
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ by ring

/-- For one turn, the equilibrium of `exists_nashEquilibrium` is an equilibrium here: the
hypothesis of `divergence_mtpo_le` can be met. -/
theorem exists_isEquilibrium_oneTurn [Nonempty Y] {α : ℝ} (hα : 0 < α) {μ : PMF Y}
    (hμ : ∀ y, μ y ≠ 0) : ∃ σ, IsEquilibrium (oneTurn P hP y₀) α (toPolicy μ) σ := by
  obtain ⟨πs, -, -, -, -, -, hall⟩ :=
    Cslib.MachineLearning.PreferenceGame.exists_nashEquilibrium hP hμ hα
  have hπs : ∀ q : PMF Y,
      1 / 2 ≤ Cslib.MachineLearning.PreferenceGame.regularizedPreference P μ α πs q :=
    (hall πs).2 rfl
  refine ⟨toPolicy πs, isPolicy_toPolicy πs, fun π' hπ' ↦ ?_⟩
  have hsum : ∑ y, ENNReal.ofReal (π' 0 y₀ y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hπ'.1 0 y₀ y, hπ'.2 0 y₀, ENNReal.ofReal_one]
  set q : PMF Y := PMF.ofFintype (fun y ↦ ENNReal.ofReal (π' 0 y₀ y)) hsum
  have hq : toPolicy q 0 y₀ = π' 0 y₀ := by
    funext y
    simp [toPolicy, q, ENNReal.toReal_ofReal (hπ'.1 0 y₀ y)]
  have e : regularizedPreference (oneTurn P hP y₀) α (toPolicy μ) (toPolicy πs) π' =
      regularizedPreference (oneTurn P hP y₀) α (toPolicy μ) (toPolicy πs) (toPolicy q) := by
    rw [regularizedPreference_oneTurn, regularizedPreference_oneTurn, hq]
  rw [e, regularizedPreference_oneTurn_eq hμ]
  exact hπs q

/-- The one-turn game with the indifferent preference `P ≡ 1/2`. -/
noncomputable def halfGame (y₀ : Y) : Game Y Y :=
  oneTurn (fun _ _ ↦ 1 / 2) (fun _ _ ↦ by norm_num) y₀

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- For `α > 0`, a full-support reference policy and the indifferent preference `P ≡ 1/2`, the
reference policy is an equilibrium and every iterate equals it. -/
theorem mtpo_halfGame {α : ℝ} (hα : 0 < α) {μ : ℕ → Y → Y → ℝ} (hμ1 : IsPolicy μ)
    (hμ : ∀ h x y, 0 < μ h x y) :
    IsEquilibrium (halfGame y₀) α μ μ ∧ ∀ t, mtpo (halfGame y₀) α μ t = μ := by
  unfold halfGame
  have hkl0 : ∀ h x, kl (μ h x) (μ h x) = 0 := fun h x ↦ by
    simp [MathlibExt.GameTheory.RegularizedReplicator.relEntropy, div_self (hμ h x _).ne']
  refine ⟨⟨hμ1, fun π' hπ' ↦ ?_⟩, ?_⟩
  · rw [regularizedPreference_oneTurn, hkl0]
    have hpref : ∑ y, ∑ y', μ 0 y₀ y * π' 0 y₀ y' * (1 / 2 : ℝ) = 1 / 2 := by
      simp only [← sum_mul, ← mul_sum, hμ1.2 0 y₀, hπ'.2 0 y₀]
      norm_num
    have hkl := (Real.sum_mul_log_div_nonneg_eq_zero_iff (π' 0 y₀) (μ 0 y₀) (hπ'.1 0 y₀)
      (fun y ↦ (hμ 0 y₀ y).le) (fun y hy ↦ absurd hy (hμ 0 y₀ y).ne')
      ((hπ'.2 0 y₀).trans (hμ1.2 0 y₀).symm)).1
    rw [hpref]
    have : 0 ≤ α * kl (π' 0 y₀) (μ 0 y₀) := mul_nonneg hα.le hkl
    linarith
  · set G := oneTurn (Y := Y) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ by norm_num) y₀ with hG
    have hr : ∀ x, prefAgainst G μ x = 1 / 2 := fun x ↦ by
      have hd : stateLaw G μ 1 = μ 0 y₀ := by rw [hG, stateLaw_oneTurn]
      simp only [prefAgainst, show G.horizon = 1 from rfl, hd,
        show G.pref x = fun _ ↦ 1 / 2 from rfl, ← mul_sum, hμ1.2 0 y₀]
      norm_num
    have hQ : ∀ h x y, qValue G α μ μ (prefAgainst G μ) h x y = 1 / 2 := fun h x y ↦ by
      have hv : ∀ x', value G α μ μ (prefAgainst G μ) (h + 1) x' = 1 / 2 := fun x' ↦ by
        rw [value_of_le G α μ μ _ (show G.horizon ≤ h + 1 by simp [G, oneTurn]), hr]
      simp only [qValue, hv]
      simp [G, oneTurn]
    have hstep : ∀ η, step G α η μ μ = μ := fun η ↦ by
      funext h x y
      simp only [step, hQ]
      have e : ∀ z, μ h x z ^ (α * η) * μ h x z ^ (1 - α * η) * Real.exp (η * (1 / 2)) =
          μ h x z * Real.exp (η * (1 / 2)) := fun z ↦ by
        rw [← Real.rpow_add (hμ h x z), add_sub_cancel, Real.rpow_one]
      rw [e, sum_congr rfl fun z _ ↦ e z, ← sum_mul, hμ1.2 h x, one_mul,
        mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [mtpo, ih, hstep]

end CSLibExtTest.MachineLearning.PreferenceGames.MultiTurnMirrorDescentTests
