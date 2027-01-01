/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MultipleImportanceSampling

/-!
# Tests for combining draws from several laws

* Two laws `(3/4, 1/4)` and `(0, 1)` with one draw each and values `(0, 1)`: equal shares at the
  second answer give variance `3/4` and balance shares `3/25`; the latter variance is at most the
  former plus `1/2`.
* One law `(1/4, 3/4)`, three draws and the values `(1/2, 1/2)`: plain importance sampling, with
  mean `1` and variance `1/9`.
* A group with no draws contributes nothing to the variance.
* Without the condition that a share vanishes where its law has weight zero, the estimate can be
  biased: here it is always `0` while the total is `1`.

Every hypothesis of the statements is proved.
-/

open Finset MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.MultipleImportanceSampling

namespace MathlibExtTest.Probability.MultipleImportanceSampling

/-- **Two checkpoints at `δ = 1/4`.** The equal shares give the variance `3/4` and the balance
shares `3/25`. -/
theorem two_checkpoints_quarter :
    variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws (1 / 4) s.1 (ω s))
        (combined (fun _ => 1) (twoLaws (1 / 4)) halfShares secondAnswer) = 3 / 4 ∧
    variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws (1 / 4) s.1 (ω s))
        (combined (fun _ => 1) (twoLaws (1 / 4)) (balance (fun _ => 1) (twoLaws (1 / 4)))
          secondAnswer) = 3 / 25 := by
  obtain ⟨h1, h2, -⟩ := two_checkpoints (δ := 1 / 4) (by norm_num)
  rw [h1, h2]
  norm_num

/-- **The comparison theorem on the example at `δ = 1/4`.** The variance of the balance shares is
at most the variance of the equal shares plus `(1 - 1/2) · 1² = 1/2`; every hypothesis is
checked. -/
theorem compare_quarter :
    variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws (1 / 4) s.1 (ω s))
        (combined (fun _ => 1) (twoLaws (1 / 4)) (balance (fun _ => 1) (twoLaws (1 / 4)))
          secondAnswer) ≤
      variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws (1 / 4) s.1 (ω s))
          (combined (fun _ => 1) (twoLaws (1 / 4)) halfShares secondAnswer) + 1 / 2 := by
  have h := variance_balance_le (n := fun _ => 1) (q := twoLaws (1 / 4)) (w := halfShares)
    (h := secondAnswer) (m := 1) (fun i y => ?_) (fun i => ?_) (fun y => ?_) (fun i y => ?_)
    (fun y hy => ?_) (fun i y hy => ?_) le_rfl (fun _ => le_rfl)
  · simp only [secondAnswer, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_const, Nat.cast_one] at h
    norm_num at h ⊢
    exact h
  · fin_cases i <;> fin_cases y <;> norm_num [twoLaws]
  · fin_cases i <;> simp [twoLaws, Fin.sum_univ_two]
  · fin_cases y <;> norm_num [secondAnswer]
  · fin_cases i <;> fin_cases y <;> norm_num [halfShares]
  · fin_cases y
    · simp [secondAnswer] at hy
    · simp [halfShares, Fin.sum_univ_two]
      norm_num
  · fin_cases i <;> fin_cases y <;> simp_all [twoLaws, halfShares]

/-- The law `(1/4, 3/4)` of one group. -/
noncomputable def oneLaw : Fin 1 → Fin 2 → ℝ := fun _ => ![1 / 4, 3 / 4]

/-- The values `(1/2, 1/2)`. -/
noncomputable def halfValues : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- **Plain importance sampling.** With one law `(1/4, 3/4)`, three draws, the values `(1/2, 1/2)`
and the share `1`, the estimate has mean `1` and variance `1/9`. -/
theorem plain_importance :
    expectation (fun ω : (Σ _ : Fin 1, Fin 3) → Fin 2 => ∏ s, oneLaw s.1 (ω s))
        (combined (fun _ => 3) oneLaw (fun _ _ => 1) halfValues) = 1 ∧
      variance (fun ω : (Σ _ : Fin 1, Fin 3) → Fin 2 => ∏ s, oneLaw s.1 (ω s))
        (combined (fun _ => 3) oneLaw (fun _ _ => 1) halfValues) = 1 / 9 := by
  have hq : ∀ i, ∑ y, oneLaw i y = 1 := fun i => by
    simp [oneLaw, Fin.sum_univ_two]
    norm_num
  have hw0 : ∀ i y, oneLaw i y = 0 → (fun _ _ => (1 : ℝ)) i y = 0 := by
    intro i y hy
    fin_cases y <;> norm_num [oneLaw] at hy
  refine ⟨?_, ?_⟩
  · rw [expectation_combined hq (fun _ => by norm_num) (fun y _ => by simp) hw0]
    simp [halfValues, Fin.sum_univ_two]
    norm_num
  · rw [variance_combined hq hw0]
    simp [oneLaw, halfValues, Fin.sum_univ_two]
    norm_num

/-- Two groups: the law `(1/2, 1/2)` with two draws and the law `(1, 0)` with none. -/
noncomputable def lawsWithEmpty : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1, 0]]

/-- **A group with no draws.** With two draws from `(1/2, 1/2)`, no draw from `(1, 0)`, the shares
`1` and `0` and the value `1` at the first answer, the variance is `1/2`, that of the first group
alone. -/
theorem empty_group :
    variance (fun ω : (Σ i : Fin 2, Fin (![2, 0] i)) → Fin 2 => ∏ s, lawsWithEmpty s.1 (ω s))
      (combined ![2, 0] lawsWithEmpty ![![1, 1], ![0, 0]] ![1, 0]) = 1 / 2 := by
  have hq : ∀ i, ∑ y, lawsWithEmpty i y = 1 := by
    intro i
    fin_cases i <;> simp [lawsWithEmpty, Fin.sum_univ_two]; norm_num
  have hw0 : ∀ i y, lawsWithEmpty i y = 0 → (![![1, 1], ![0, 0]] : Fin 2 → Fin 2 → ℝ) i y = 0 := by
    intro i y hy
    fin_cases i <;> fin_cases y <;> simp_all [lawsWithEmpty]
  rw [variance_combined hq hw0]
  simp [lawsWithEmpty, Fin.sum_univ_two]
  norm_num

/-- The laws `(1, 0)` and `(3/4, 1/4)` of two groups. -/
noncomputable def supportLaws : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![3 / 4, 1 / 4]]

/-- The shares `(1, 1)` for the first group and `(0, 0)` for the second: they sum to one at every
answer, but the first group has share `1` at the second answer, where its law has weight `0`. -/
noncomputable def supportShares : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

/-- **The support condition cannot be dropped.** With one draw from each of `(1, 0)` and `(3/4,
1/4)`, shares `(1, 1)` and `(0, 0)` and values `(0, 1)`, the shares sum to one at every answer, but
the estimate is always `0` while the total is `1`. -/
theorem support_needed :
    (∀ y, ∑ a, supportShares a y = 1) ∧ ∑ y, secondAnswer y = 1 ∧
      expectation (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, supportLaws s.1 (ω s))
        (combined (fun _ => 1) supportLaws supportShares secondAnswer) = 0 := by
  refine ⟨fun y => ?_, by simp [secondAnswer, Fin.sum_univ_two], ?_⟩
  · fin_cases y <;> simp [supportShares, Fin.sum_univ_two]
  · have h0 : combined (fun _ => 1) supportLaws supportShares secondAnswer = fun _ => 0 := by
      funext ω
      refine sum_eq_zero fun s _ => ?_
      obtain ⟨a, j⟩ := s
      generalize ω ⟨a, j⟩ = y
      fin_cases a <;> fin_cases y <;> simp [supportLaws, supportShares, secondAnswer]
    rw [h0]
    simp [expectation]

end MathlibExtTest.Probability.MultipleImportanceSampling
