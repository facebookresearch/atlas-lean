/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SurpriseAndInformationGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Tests for rewarding surprise or rewarding what was learned

* The example of a hidden bit, a fair coin and a look, at the uniform belief: the coin and the look
  both have mean surprise $\log 2$; the look brings the gain $\log 2$ and the coin $0$. After the
  look sees `true` the belief is the point mass at `true`, where the look brings nothing and the
  coin still the surprise $\log 2$.
* For every belief the coin never brings more gain than the look.
* A single unlikely observation brings a gain above $\log 2$: from the belief $(1/4, 3/4)$, the
  look that sees `false` brings $\log 4$. The bound $\log N$ holds only on average.
* The noise bound of the one-step theorem with the coin, for every belief.
* One hypothesis: no gain in one step, and a total mean gain of at most $0$ over any number of
  rounds with the policy of the next item.
* The example over `T` rounds with a policy that looks until it has seen `true` and then plays the
  coin: every hypothesis of the theorem on histories is proved, and the total mean gain is at most
  $\log 2$. With no round the mean entropy of the posterior is the entropy of the prior.
-/

open Finset Real MathlibExt.Probability.Statistics.Bayesian
open CSLibExt.MachineLearning.SurpriseAndInformationGain

namespace CSLibExtTest.MachineLearning.SurpriseAndInformationGain

-- The laws of the observations: the coin (`false`) and the look at the bit (`true`).
private noncomputable def p : Bool → Bool → Bool → ℝ := fun θ a o ↦
  if a then (if o = θ then 1 else 0) else 1 / 2

private theorem p_nonneg (θ a o : Bool) : 0 ≤ p θ a o := by
  simp only [p]
  split_ifs <;> norm_num

private theorem sum_p (θ a : Bool) : ∑ o, p θ a o = 1 := by
  cases a <;> cases θ <;> simp [p]

-- The uniform belief on the bit.
private noncomputable def u : Bool → ℝ := fun _ ↦ 1 / 2

private theorem u_nonneg (θ : Bool) : 0 ≤ u θ := by norm_num [u]

private theorem sum_u : ∑ θ, u θ = 1 := by norm_num [u]

private theorem entropy_u : ∑ θ, negMulLog (u θ) = log 2 := by
  simp only [u, Fintype.sum_bool, negMulLog, one_div, log_inv]
  ring

-- The example at the uniform belief.
example :
    ∑ o, negMulLog (finiteEvidence u (fun θ ↦ p θ false o)) = log 2 ∧
    ∑ o, negMulLog (finiteEvidence u (fun θ ↦ p θ true o)) = log 2 ∧
    ∑ o, finiteEvidence u (fun θ ↦ p θ true o) *
      ∑ θ, finitePosterior u (fun θ ↦ p θ true o) θ *
        log (finitePosterior u (fun θ ↦ p θ true o) θ / u θ) = log 2 ∧
    ∑ o, finiteEvidence u (fun θ ↦ p θ false o) *
      ∑ θ, finitePosterior u (fun θ ↦ p θ false o) θ *
        log (finitePosterior u (fun θ ↦ p θ false o) θ / u θ) = 0 := by
  have h := coin_and_look u u_nonneg sum_u
  simp only at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -, -⟩ := h
  exact ⟨h1, h3.trans entropy_u, h4.trans entropy_u, h2⟩

-- After the look sees `true`, the belief is the point mass at `true`: there the look brings neither
-- surprise nor gain, while the coin still brings the surprise `log 2` and no gain.
example :
    finitePosterior u (fun θ ↦ p θ true true) = (fun θ ↦ if θ = true then 1 else 0) ∧
    ∑ o, negMulLog (finiteEvidence (fun θ ↦ if θ = true then 1 else 0) (fun θ ↦ p θ true o)) = 0 ∧
    ∑ o, negMulLog
      (finiteEvidence (fun θ ↦ if θ = true then 1 else 0) (fun θ ↦ p θ false o)) = log 2 := by
  have h := coin_and_look u u_nonneg sum_u
  simp only at h
  obtain ⟨-, -, h3, h4⟩ := h
  have hpos : finiteEvidence u (fun θ ↦ p θ true true) ≠ 0 := by
    simp [finiteEvidence, u, p]
  refine ⟨h3 true hpos, (h4 true).1, ?_⟩
  have hδ := coin_and_look (fun θ ↦ if θ = true then 1 else 0) (fun θ ↦ by split_ifs <;> norm_num)
    (by simp)
  simp only at hδ
  exact hδ.1.1

-- For every belief the coin never brings more gain than the look.
example (σ : Bool → ℝ) (hσ0 : ∀ θ, 0 ≤ σ θ) (hσ1 : ∑ θ, σ θ = 1) :
    ∑ o, finiteEvidence σ (fun θ ↦ p θ false o) *
      ∑ θ, finitePosterior σ (fun θ ↦ p θ false o) θ *
        log (finitePosterior σ (fun θ ↦ p θ false o) θ / σ θ) ≤
    ∑ o, finiteEvidence σ (fun θ ↦ p θ true o) *
      ∑ θ, finitePosterior σ (fun θ ↦ p θ true o) θ *
        log (finitePosterior σ (fun θ ↦ p θ true o) θ / σ θ) := by
  have h := coin_and_look σ hσ0 hσ1
  simp only at h
  have hl := (surprise_eq_informationGain_add_noise σ hσ0 hσ1 (fun θ o ↦ p θ true o)
    (fun θ o ↦ p_nonneg θ true o) (fun θ ↦ sum_p θ true)).2.2.1
  have hc : ∑ o, finiteEvidence σ (fun θ ↦ p θ false o) *
      ∑ θ, finitePosterior σ (fun θ ↦ p θ false o) θ *
        log (finitePosterior σ (fun θ ↦ p θ false o) θ / σ θ) = 0 := h.1.2
  rw [hc]
  exact hl

-- A single unlikely observation can bring a gain above `log 2`: from the belief `(1/4, 3/4)`, the
-- look that sees `false` brings the gain `log 4`.
example :
    let ρ : Bool → ℝ := fun θ ↦ if θ then 3 / 4 else 1 / 4
    ∑ θ, finitePosterior ρ (fun θ ↦ p θ true false) θ *
      log (finitePosterior ρ (fun θ ↦ p θ true false) θ / ρ θ) = log 4 ∧ log 2 < log 4 := by
  intro ρ
  have h := coin_and_look ρ (fun θ ↦ by cases θ <;> norm_num [ρ]) (by norm_num [ρ])
  simp only at h
  have hpos : finiteEvidence ρ (fun θ ↦ p θ true false) ≠ 0 := by
    norm_num [finiteEvidence, ρ, p]
  have hpost : finitePosterior ρ (fun θ ↦ p θ true false) = fun θ ↦ if θ = false then 1 else 0 :=
    h.2.2.1 false hpos
  rw [hpost]
  refine ⟨?_, log_lt_log (by norm_num) (by norm_num)⟩
  simp only [Fintype.sum_bool]
  norm_num [ρ]

-- The noise bound with the coin: for every belief the mean surprise of the coin is at least
-- `log 2`.
example (σ : Bool → ℝ) (hσ0 : ∀ θ, 0 ≤ σ θ) (hσ1 : ∑ θ, σ θ = 1) :
    log 2 ≤ ∑ o, negMulLog (finiteEvidence σ (fun θ ↦ p θ false o)) := by
  have h := surprise_eq_informationGain_add_noise σ hσ0 hσ1 (fun θ o ↦ p θ false o)
    (fun θ o ↦ p_nonneg θ false o) (fun θ ↦ sum_p θ false)
  simp only at h
  refine h.2.2.2 (log 2) fun θ ↦ le_of_eq ?_
  simp only [p, Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, negMulLog, one_div, log_inv]
  ring

-- One hypothesis: an observation brings no gain.
example (q : Unit → Bool → ℝ) (hq0 : ∀ θ o, 0 ≤ q θ o) (hq1 : ∀ θ, ∑ o, q θ o = 1) :
    ∑ o, finiteEvidence (fun _ ↦ 1) (fun θ ↦ q θ o) *
      ∑ θ, finitePosterior (fun _ ↦ 1) (fun θ ↦ q θ o) θ *
        log (finitePosterior (fun _ ↦ 1) (fun θ ↦ q θ o) θ / 1) = 0 := by
  have h := surprise_eq_informationGain_add_noise (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (by simp) q hq0 hq1
  simp only at h
  obtain ⟨-, h2, h3, -⟩ := h
  have hpost : ∀ o, 0 ≤ ∑ θ, negMulLog (finitePosterior (fun _ ↦ (1 : ℝ)) (fun θ ↦ q θ o) θ) := by
    intro o
    refine sum_nonneg fun θ _ ↦ negMulLog_nonneg
      (finitePosterior_nonneg (fun _ ↦ zero_le_one) (fun θ ↦ hq0 θ o) θ) ?_
    by_cases hE : finiteEvidence (fun _ ↦ (1 : ℝ)) (fun θ ↦ q θ o) = 0
    · rw [finitePosterior_eq_zero_of_finiteEvidence_eq_zero hE]
      exact zero_le_one
    · have := sum_finitePosterior hE
      simp only [Finset.univ_unique, sum_singleton] at this
      exact this.le
  have hle : ∑ o, finiteEvidence (fun _ ↦ (1 : ℝ)) (fun θ ↦ q θ o) *
      ∑ θ, negMulLog (finitePosterior (fun _ ↦ (1 : ℝ)) (fun θ ↦ q θ o) θ) ≥ 0 :=
    sum_nonneg fun o _ ↦ mul_nonneg
      (finiteEvidence_nonneg (fun _ ↦ zero_le_one) fun θ ↦ hq0 θ o) (hpost o)
  simp only [negMulLog_one, sum_const, card_univ, Fintype.card_unit, one_smul] at h2
  linarith

-- A policy that looks until it has seen `true` and then plays the coin.
open scoped Classical in
private noncomputable def κ : (t : ℕ) → (Fin t → Bool × Bool) → Bool → ℝ := fun _ g a ↦
  if ∃ s, (g s) = (true, true) then (if a then 0 else 1) else (if a then 1 else 0)

private theorem κ_nonneg (t : ℕ) (g : Fin t → Bool × Bool) (a : Bool) : 0 ≤ κ t g a := by
  simp only [κ]
  split_ifs <;> norm_num

private theorem sum_κ (t : ℕ) (g : Fin t → Bool × Bool) : ∑ a, κ t g a = 1 := by
  simp only [κ]
  split_ifs <;> simp

-- Over `T` rounds with the policy `κ` the total mean gain is at most `log 2`.
open scoped Classical in
example (T : ℕ) :
    ∑ θ, ∑ h : Fin T → Bool × Bool, (u θ * ∏ t : Fin T, κ t (Fin.take t t.isLt.le h) (h t).1 *
      p θ (h t).1 (h t).2) * ∑ t : Fin T,
        ∑ θ, finitePosterior u (fun θ ↦ ∏ s : Fin ((t : ℕ) + 1),
          p θ (Fin.take ((t : ℕ) + 1) t.isLt h s).1 (Fin.take ((t : ℕ) + 1) t.isLt h s).2) θ *
          log (finitePosterior u (fun θ ↦ ∏ s : Fin ((t : ℕ) + 1),
            p θ (Fin.take ((t : ℕ) + 1) t.isLt h s).1 (Fin.take ((t : ℕ) + 1) t.isLt h s).2) θ /
            finitePosterior u (fun θ ↦ ∏ s : Fin t,
              p θ (Fin.take t t.isLt.le h s).1 (Fin.take t t.isLt.le h s).2) θ) ≤ log 2 := by
  have h := expected_sum_informationGain u u_nonneg sum_u p (fun θ a o ↦ p_nonneg θ a o)
    (fun θ a ↦ sum_p θ a) κ κ_nonneg sum_κ T
  simp only at h
  obtain ⟨-, h2, h3, -, -⟩ := h
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  rw [entropy_u] at h2
  exact h2

-- No round: the mean entropy of the posterior is the entropy of the prior.
open scoped Classical in
example :
    ∑ θ, ∑ h : Fin 0 → Bool × Bool, (u θ * ∏ t : Fin 0, κ t (Fin.take t t.isLt.le h) (h t).1 *
      p θ (h t).1 (h t).2) * ∑ θ', negMulLog (finitePosterior u (fun θ ↦ ∏ s : Fin 0,
        p θ (h s).1 (h s).2) θ') = log 2 := by
  have h := expected_sum_informationGain u u_nonneg sum_u p (fun θ a o ↦ p_nonneg θ a o)
    (fun θ a ↦ sum_p θ a) κ κ_nonneg sum_κ 0
  simp only at h
  obtain ⟨h1, -, -, -, -⟩ := h
  simp only [Fin.sum_univ_zero, mul_zero, sum_const_zero, entropy_u] at h1
  linarith

-- One hypothesis: over any number of rounds with the policy `κ` the total mean gain is at most `0`.
example (p₁ : Unit → Bool → Bool → ℝ) (hp0 : ∀ θ a o, 0 ≤ p₁ θ a o)
    (hp1 : ∀ θ a, ∑ o, p₁ θ a o = 1) (T : ℕ) :
    ∑ θ, ∑ h : Fin T → Bool × Bool, ((1 : ℝ) * ∏ t : Fin T,
      κ t (Fin.take t t.isLt.le h) (h t).1 * p₁ θ (h t).1 (h t).2) * ∑ t : Fin T,
        ∑ θ, finitePosterior (fun _ ↦ 1) (fun θ ↦ ∏ s : Fin ((t : ℕ) + 1),
          p₁ θ (Fin.take ((t : ℕ) + 1) t.isLt h s).1 (Fin.take ((t : ℕ) + 1) t.isLt h s).2) θ *
          log (finitePosterior (fun _ ↦ 1) (fun θ ↦ ∏ s : Fin ((t : ℕ) + 1),
            p₁ θ (Fin.take ((t : ℕ) + 1) t.isLt h s).1 (Fin.take ((t : ℕ) + 1) t.isLt h s).2) θ /
            finitePosterior (fun _ ↦ 1) (fun θ ↦ ∏ s : Fin t,
              p₁ θ (Fin.take t t.isLt.le h s).1 (Fin.take t t.isLt.le h s).2) θ) ≤ 0 := by
  have h := expected_sum_informationGain (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by simp)
    p₁ hp0 hp1 κ κ_nonneg sum_κ T
  simp only at h
  obtain ⟨-, h2, h3, -, -⟩ := h
  simp only [Fintype.card_unit, Nat.cast_one, log_one] at h3
  exact h2.trans h3

end CSLibExtTest.MachineLearning.SurpriseAndInformationGain
