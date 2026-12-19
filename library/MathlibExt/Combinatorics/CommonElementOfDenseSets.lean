/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A common element of many dense sets

Let `A i ⊆ β` (`i ∈ ι`) be finite sets with `#A i ≥ #β / k i` for positive integers `k i`. Then
some element of `β` lies in at least `#ι ^ 2 / ∑ i, k i` of the sets `A i`.

Double counting gives `∑ b, #{i | b ∈ A i} = ∑ i, #A i ≥ #β * ∑ i, 1 / k i`, and by the
Cauchy–Schwarz (or AM–HM) inequality `∑ i, 1 / k i ≥ #ι ^ 2 / ∑ i, k i`; some `b` is at least
the average.

## Main results

* `Finset.exists_sq_card_div_sum_le_card_filter_mem`: the common element.
-/

@[expose] public section

open Finset

namespace Finset

/-- If finite sets `A i ⊆ β` satisfy `#β / k i ≤ #A i` for positive integers `k i`, then some
`b : β` lies in at least `#ι ^ 2 / ∑ i, k i` of them. -/
theorem exists_sq_card_div_sum_le_card_filter_mem {ι β : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] [Nonempty ι] [Nonempty β] (k : ι → ℕ) (A : ι → Finset β) (hk : ∀ i, 0 < k i)
    (hA : ∀ i, (Fintype.card β : ℝ) / (k i : ℝ) ≤ #(A i)) :
    ∃ b, (Fintype.card ι : ℝ) ^ 2 / ∑ i, (k i : ℝ) ≤ (#{i | b ∈ A i} : ℝ) := by
  classical
  let c : ℝ := (Fintype.card ι : ℝ) ^ 2 / ∑ i, (k i : ℝ)
  have hsum_pos : ∑ i, (k i : ℝ) > 0 :=
    Finset.sum_pos (fun i _ => Nat.cast_pos.mpr (hk i)) Finset.univ_nonempty
  have hc_le : c ≤ ∑ i, ((k i : ℝ))⁻¹ := by
    dsimp [c]
    simpa [one_div] using Finset.sq_sum_div_le_sum_sq_div Finset.univ
      (fun _ : ι => (1 : ℝ)) (fun i _ => Nat.cast_pos.mpr (hk i))
  have hβ_pos : (Fintype.card β : ℝ) > 0 := by positivity
  have hscaled : (Fintype.card β : ℝ) * c ≤ ∑ i, ((A i).card : ℝ) := by
    calc
      (Fintype.card β : ℝ) * c
          ≤ (Fintype.card β : ℝ) * ∑ i, ((k i : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hc_le hβ_pos.le
      _ = ∑ i, (Fintype.card β : ℝ) / (k i : ℝ) := by
        simp_rw [Finset.mul_sum, div_eq_mul_inv]
      _ ≤ ∑ i, ((A i).card : ℝ) := Finset.sum_le_sum fun i _ => hA i
  have hdouble_nat : (∑ i, (A i).card) =
      ∑ b, (Finset.univ.filter fun i => b ∈ A i).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    congr 1
    funext i
    simp
  have hdouble : (∑ i, ((A i).card : ℝ)) =
      ∑ b, ((Finset.univ.filter fun i => b ∈ A i).card : ℝ) := by
    exact_mod_cast hdouble_nat
  dsimp [c] at *
  by_contra h
  push Not at h
  have hlt : (∑ _b : β, ((Fintype.card ι : ℝ) ^ 2 / ∑ i, (k i : ℝ))) >
      ∑ b, ((Finset.univ.filter fun i => b ∈ A i).card : ℝ) :=
    Finset.sum_lt_sum (fun b _ => (h b).le)
      ⟨Classical.choice inferInstance, Finset.mem_univ _, h (Classical.choice inferInstance)⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  rw [hdouble] at hscaled
  linarith

end Finset
