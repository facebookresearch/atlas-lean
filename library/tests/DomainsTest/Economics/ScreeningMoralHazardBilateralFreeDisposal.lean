/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ScreeningMoralHazardBilateralFreeDisposal
public import DomainsTest.Economics.ScreeningMoralHazard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact

/-!
# Tests for bilateral free disposal and single contracts

* Two types `false ⪯ true` with the same output distributions, success with probability `1/4`
  under low effort and `3/4` under high effort, and incremental costs `1/8` and `1/16`: the
  contract paying `1/2` on success with high effort for both types is a mechanism with bilateral
  free disposal whose least working type is `false`, so the theorem gives a single contract with
  bilateral free disposal from which the principal gets at least the original `3/8` from each
  type.
* Assumption 3 cannot be dropped: with one type for whom high effort lowers output, success with
  probability `1/4` instead of `3/4`, and both efforts free, no single contract gives the principal
  the payoff `3/4` of the zero contract with low effort under the effort rule of the theorem. Every
  other hypothesis of the theorem holds there, so the theorem shows that assumption 3 fails, as a
  direct computation does too.
-/

@[expose] public section

open Finset Domains.Economics.ScreeningMoralHazard
  Domains.Economics.ScreeningMoralHazardBilateralFreeDisposal
open DomainsTest.Economics.ScreeningMoralHazard (bonus)

namespace DomainsTest.Economics.ScreeningMoralHazardBilateralFreeDisposal

/-! ### Two ordered types -/

/-- Types `false` and `true`, efforts `false` (low) and `true` (high), failure `0` and success
`1`: success has probability `1/4` under low effort and `3/4` under high effort for both types,
and high effort costs `1/8` for type `false` and `1/16` for type `true`. -/
noncomputable def twoTypeModel : Model Bool Bool 2 where
  output := ![0, 1]
  output_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  prob _ e := if e then ![1 / 4, 3 / 4] else ![3 / 4, 1 / 4]
  prob_nonneg _ e i := by
    cases e <;> fin_cases i <;> norm_num
  sum_prob _ e := by
    cases e <;> simp [Fin.sum_univ_two] <;> norm_num
  cost θ e := if e then (if θ then 1 / 16 else 1 / 8) else 0
  continuous_prob _ _ := continuous_of_discreteTopology
  continuous_cost _ := continuous_of_discreteTopology
  exists_cost_nonpos _ := ⟨false, by simp⟩

/-- The contract `bonus` with high effort for both types, a mechanism. -/
noncomputable def bonusMechanism : Mechanism twoTypeModel where
  contract _ := bonus
  effort _ := true
  limitedLiability _ i := by
    fin_cases i <;> norm_num [bonus]
  incentiveCompatible θ _ e' := by
    cases θ <;> cases e' <;> simp [Model.agentPayoff, twoTypeModel, bonus, Fin.sum_univ_two] <;>
      norm_num

/-- On two outputs a vector is nondecreasing when its second entry is at least its first. -/
theorem monotone_fin_two {g : Fin 2 → ℝ} (h : g 0 ≤ g 1) : Monotone g := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

-- The theorem applies, and the single contract it gives yields the principal at least the
-- payoff `3/8` of the original mechanism from each type.
example : ∃ w : Fin 2 → ℝ, (Monotone w ∧ Monotone fun i => twoTypeModel.output i - w i) ∧
    ∃ m' : Mechanism twoTypeModel, m'.OffersSingleContract w ∧
      ∀ θ, 3 / 8 ≤ twoTypeModel.principalPayoff θ (m'.effort θ) w := by
  obtain ⟨w, -, hw, m', hsingle, -, hdom⟩ :=
    bilateral_free_disposal_single_contract_dominance twoTypeModel
      (fun θ θ' => θ' ≤ θ) (fun θ θ' => le_total θ' θ) (fun _ _ _ h h' => h'.trans h)
      (fun _ => ⟨isClosed_discrete _, isClosed_discrete _⟩)
      (fun _ _ _ _ _ => le_rfl)
      (fun θH θL h => by
        cases θH <;> cases θL
        · simp [twoTypeModel]
        · exact absurd h (by decide)
        · norm_num [twoTypeModel]
        · simp [twoTypeModel])
      (fun θ g hg => by
        have h01 := hg (show (0 : Fin 2) ≤ 1 by decide)
        simp only [paymentGain, twoTypeModel, Fin.sum_univ_two, ite_true, ite_false,
          Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true]
        linarith)
      bonusMechanism
      (fun _ => ⟨monotone_fin_two (by norm_num [bonusMechanism, bonus]),
        monotone_fin_two (by norm_num [bonusMechanism, bonus, twoTypeModel])⟩)
      (Or.inr ⟨false, rfl, fun θ _ => Bool.false_le θ⟩)
  refine ⟨w, hw, m', hsingle, fun θ => le_trans (le_of_eq ?_) (hdom θ)⟩
  simp [Model.principalPayoff, bonusMechanism, bonus, twoTypeModel, Fin.sum_univ_two]
  norm_num

/-! ### Assumption 3 is needed -/

/-- One type, efforts `false` (low) and `true` (high), failure `0` and success `1`: success has
probability `3/4` under low effort and `1/4` under high effort, and both efforts are free. -/
noncomputable def fallModel : Model Unit Bool 2 where
  output := ![0, 1]
  output_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  prob _ e := if e then ![3 / 4, 1 / 4] else ![1 / 4, 3 / 4]
  prob_nonneg _ e i := by
    cases e <;> fin_cases i <;> norm_num
  sum_prob _ e := by
    cases e <;> simp [Fin.sum_univ_two] <;> norm_num
  cost _ _ := 0
  continuous_prob _ _ := continuous_of_discreteTopology
  continuous_cost _ := continuous_const
  exists_cost_nonpos _ := ⟨false, le_rfl⟩

/-- The zero contract with low effort, a mechanism. -/
noncomputable def zeroLow : Mechanism fallModel where
  contract _ := 0
  effort _ := false
  limitedLiability _ _ := le_rfl
  incentiveCompatible _ _ e' := by
    simp [Model.agentPayoff, fallModel]

-- Assumption 3 fails: high effort lowers the expected output.
example : paymentGain fallModel.prob () true false fallModel.output < 0 := by
  simp [paymentGain, fallModel, Fin.sum_univ_two]
  norm_num

-- No single contract with bilateral free disposal gives the principal the payoff `3/4` of the
-- zero contract with low effort, under the effort rule of the theorem.
private theorem not_exists_single_contract :
    ¬ ∃ w : Fin 2 → ℝ, (Monotone w ∧ Monotone fun i => fallModel.output i - w i) ∧
      ∃ m' : Mechanism fallModel, m'.OffersSingleContract w ∧
        (∀ θ, m'.effort θ = true ↔ fallModel.cost θ true - fallModel.cost θ false ≤
          paymentGain fallModel.prob θ true false w) ∧
        ∀ θ, fallModel.principalPayoff θ (zeroLow.effort θ) (zeroLow.contract θ) ≤
          fallModel.principalPayoff θ (m'.effort θ) w := by
  rintro ⟨w, -, m', hsingle, hrule, hdom⟩
  have h0 : 0 ≤ w 0 := hsingle () ▸ m'.limitedLiability () 0
  have h1 : 0 ≤ w 1 := hsingle () ▸ m'.limitedLiability () 1
  have hd := hdom ()
  have hold : fallModel.principalPayoff () (zeroLow.effort ()) (zeroLow.contract ()) = 3 / 4 := by
    simp [Model.principalPayoff, zeroLow, fallModel, Fin.sum_univ_two]
  rw [hold] at hd
  cases he : m'.effort () with
  | true =>
    rw [he] at hd
    simp [Model.principalPayoff, fallModel, Fin.sum_univ_two] at hd
    linarith
  | false =>
    rw [he] at hd
    simp [Model.principalPayoff, fallModel, Fin.sum_univ_two] at hd
    have hgain : 0 ≤ paymentGain fallModel.prob () true false w := by
      simp [paymentGain, fallModel, Fin.sum_univ_two]
      linarith
    have := (hrule ()).2 (by simpa [fallModel] using hgain)
    rw [he] at this
    exact Bool.false_ne_true this

-- With the order under which every type is above every other, every hypothesis of the theorem but
-- assumption 3 holds: the zero contract satisfies bilateral free disposal and no type works under
-- it. So the theorem, which would give the single contract that `not_exists_single_contract` rules
-- out, shows that assumption 3 fails.
example : ¬ ∀ θ (g : Fin 2 → ℝ), Monotone g → 0 ≤ paymentGain fallModel.prob θ true false g := by
  intro hrise
  obtain ⟨w, -, hw⟩ :=
    bilateral_free_disposal_single_contract_dominance fallModel (fun _ _ => True)
      (fun _ _ => Or.inl trivial) (fun _ _ _ _ _ => trivial)
      (fun _ => ⟨isClosed_discrete _, isClosed_discrete _⟩) (fun _ _ _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl) hrise zeroLow
      (fun _ => ⟨monotone_const, monotone_fin_two (by norm_num [zeroLow, fallModel])⟩)
      (Or.inl fun _ => rfl)
  exact not_exists_single_contract ⟨w, hw⟩

end DomainsTest.Economics.ScreeningMoralHazardBilateralFreeDisposal
