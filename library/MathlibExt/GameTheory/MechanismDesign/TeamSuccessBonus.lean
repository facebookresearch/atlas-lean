/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Preventing coordinated shirking in a team paid only on success -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TeamSuccessBonus
open Finset

/-- **Coalitional incentive constraint for a success-only team contract.** When all work,
success has probability $p$. A deviating member $i$ saves $c_i$ by shirking and multiplies
that probability by $r_i$. If members of $D⊆S$ shirk and everyone else continues to work,
the coalition $S$ loses the success bonuses of all its members with the corresponding
probability difference. Transfers within $S$ cancel from its joint payoff. The contract
is stable if no such deviation strictly improves joint payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, models effort on a joint
assignment. The multiplicative success technology and coalition constraints are defined here. -/
def Stable {I : Type*} (p : ℝ) (r c b : I → ℝ) := ∀ S D : Finset I, D ⊆ S →
  (∑ i ∈ D, c i) ≤ p * (1-∏ i ∈ D, r i) * (∑ i ∈ S, b i)

/-- **When individual bonuses already deter coordinated deviations.** Assume a finite team,
nonnegative cost savings and success bonuses, $0<p≤1$, and $0≤r_i<1$. The unique componentwise least
stable bonus vector pays $c_i/[p(1-r_i)]$ to each player on team success. Thus feasible
bonuses under a total budget exist exactly when their floors sum to at most the budget,
and the minimum-budget vector is unique. In particular testing a sole shirker acting on
its own suffices even against coalitions whose other members keep working and can share
transfers. Zero savings require no bonus. The statement concerns unilateral or coalition
deviations *from all work*, not uniqueness of a play equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, concerns joint work choices.
The coalition equivalence and the least success-contingent budget are proved here. -/
theorem implement {I : Type*} [Fintype I] (p : ℝ) (prob : p ∈ Set.Ioc 0 1) (r c : I → ℝ)
    (rates : ∀ i, r i ∈ Set.Ico 0 1) (cost : ∀ i, 0 ≤ c i) :
    let floor := fun i => c i / (p * (1 - r i)); let B := ∑ i, floor i
    (∀ b, (∀ i, 0 ≤ b i) → (Stable p r c b ↔ ∀ i, floor i ≤ b i)) ∧ Stable p r c floor ∧
      (∀ K, (∃ b, (∀ i, 0 ≤ b i) ∧ Stable p r c b ∧ (∑ i, b i) ≤ K) ↔ B ≤ K) ∧
      ∀ b, (∀ i, 0 ≤ b i) → Stable p r c b → (∑ i, b i)=B → b=floor := by
  classical
  intro floor B
  have pos i : 0 < p * (1 - r i) := mul_pos prob.1 (sub_pos.mpr (rates i).2)
  have fn i : 0 ≤ floor i := div_nonneg (cost i) (pos i).le
  have prodLe (S : Finset I) : (∏ i ∈ S, r i) ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      exact (mul_le_mul_of_nonneg_left ih (rates i).1).trans (by simpa using (rates i).2.le)
  have law b (nn : ∀ i, 0 ≤ b i) : Stable p r c b ↔ ∀ i, floor i ≤ b i := by
    constructor
    · intro stable i; have h := stable {i} {i} (Subset.rfl)
      apply (div_le_iff₀ (pos i)).2; simpa [mul_comm (b i)] using h
    · intro lower S D sub
      let m := p * (1-∏ i ∈ D, r i)
      have mn : 0 ≤ m := mul_nonneg prob.1.le (sub_nonneg.mpr (prodLe D))
      have each i (hi : i ∈ D) : c i ≤ m * b i := by
        have e := prod_erase_mul D r hi
        have h := mul_le_mul_of_nonneg_right (prodLe (D.erase i)) (rates i).1
        rw [e, one_mul] at h
        have v := (div_le_iff₀ (pos i)).1 (lower i)
        have z : p * (1 - r i) ≤ m := mul_le_mul_of_nonneg_left (by linarith) prob.1.le
        nlinarith only [v, mul_nonneg (sub_nonneg.mpr z) (nn i)]
      have h := sum_le_sum each; rw [← mul_sum] at h
      have z := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)
      exact h.trans (mul_le_mul_of_nonneg_left z mn)
  have works := (law floor fn).2 (fun _ => le_rfl)
  refine ⟨law, works, ?_, ?_⟩
  · intro K; constructor
    · rintro ⟨b, nn, ok, cap⟩; exact (sum_le_sum (fun i _ => (law b nn).1 ok i)).trans cap
    · intro budget; exact ⟨floor, fn, works, budget⟩
  · intro b nn ok eq; funext i; exact ((sum_eq_sum_iff_of_le (fun j _ =>
      (law b nn).1 ok j)).1 eq.symm i (mem_univ i)).symm

end MathlibExt.GameTheory.TeamSuccessBonus
