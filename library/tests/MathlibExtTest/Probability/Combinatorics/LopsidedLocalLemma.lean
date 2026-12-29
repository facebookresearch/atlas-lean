/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Combinatorics.LopsidedLocalLemma

/-!
# Tests for the lopsided local lemma

Eight outcomes and the event that the first one occurs, with weight `1 / 8` and no conflict; and
no event at all, where the bound is an equality.
-/

namespace LopsidedLocalLemmaTest

open Finset MathlibExt.Probability.Combinatorics

/-- One event of proportion `1 / 8`. -/
example : Real.exp (-1 / 2) * 8 ≤
    (#((univ : Finset (Fin 8)).filter fun ω => ω ≠ 0) : ℝ) := by
  have h := exp_mul_card_le_card_forall_not (A := (univ : Finset (Fin 8)))
    (bad := fun (_ : ℕ) ω => ω = 0) (C := fun _ _ => False) (q := fun _ => 1 / 8) (I := {0})
    (fun _ _ J _ _ => by
      rcases J.eq_empty_or_nonempty with rfl | ⟨j, hJ⟩
      · simp [show #((univ : Finset (Fin 8)).filter fun ω => ω = 0) = 1 by decide]
      · refine le_of_eq_of_le (b := 0) ?_ (by positivity)
        rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        exact fun ω hω => (mem_filter.1 hω).2 _ hJ)
    (by simp) (fun _ _ => by norm_num) (by simp)
  calc Real.exp (-1 / 2) * 8 = Real.exp (-4 * ∑ _i ∈ {0}, 1 / 8) * #(univ : Finset (Fin 8)) := by
        norm_num
    _ ≤ _ := h
    _ = _ := by
        rw [Nat.cast_inj]
        congr 1

/-- No event: the bound is an equality. -/
example (A : Finset ℕ) : Real.exp (-4 * ∑ _i ∈ (∅ : Finset ℕ), (0 : ℝ)) * #A =
    #(A.filter fun ω => ∀ j ∈ (∅ : Finset ℕ), ¬ ω = j) := by
  simp

end LopsidedLocalLemmaTest
