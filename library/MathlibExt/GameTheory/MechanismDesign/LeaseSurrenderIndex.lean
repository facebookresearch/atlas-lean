/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import MathlibExt.GameTheory.MechanismDesign.SeveranceReviewCalendar
import Mathlib.Tactic

/-! # Rent-indexed surrender fees with a strict exit rule -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LeaseSurrenderIndex
open Finset

/-- **Index-linked surrender charge.** At public market index $m_i$ the tenant pays
$a+b m_i$ on surrender and pays nothing on staying. A tenant whose gain from moving
equals the fee stays. Hence the largest gain $l_i$ among those designated to stay must
be at most the indexed fee, while the smallest gain $u_i$ among designated movers must
be strictly above it. Intercepts and index sensitivities are real; the decision bands
may incorporate any required nonnegative floor.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, concerns transfer
between two parties. The lease exit charges and tie convention are defined here. -/
abbrev charge (m a b : ℝ) := SeveranceReviewCalendar.cost a b m

/-- **Which indexed fee schedules implement the desired surrenders and finance a target?**
Take a finite nonempty list of markets, nonnegative surrender volumes with positive
sum $Q$, and a minimum receipt $R$. At slope $b$ all feasible intercepts form
$[L,U)$, with $U$ the least adjusted move threshold and $L$ the larger of the highest
adjusted stay threshold and the revenue intercept $(R-b\sum_i q_i m_i)/Q$. A slope
works precisely when every adjusted stay threshold is strictly below every adjusted
move threshold *and* the receipt at the limiting upper intercept strictly exceeds $R$.
The latter inequality is strict despite the weak budget requirement, since a move at
equality does not occur. For a feasible slope the entire revenue interval is obtained,
including its lower endpoint but never its upper one. No ordering of market indices is
assumed, so equal indices are tested without division by an index difference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, asks about trade.
The indexed surrender and financing characterization is derived here. -/
theorem schedules {I : Type*} [Fintype I] [Nonempty I] (m l u q : I → ℝ) (R b : ℝ)
    (volume : 0 < ∑ i, q i) :
    let Q := ∑ i, q i; let Z := ∑ i, q i * m i
    let bill := fun a => ∑ i, q i * charge (m i) a b
    let works := fun a => (∀ i, l i ≤ charge (m i) a b ∧ charge (m i) a b < u i) ∧ R ≤ bill a
    let F := univ.sup' univ_nonempty (fun i => l i - b * m i)
    let U := univ.inf' univ_nonempty (fun i => u i - b * m i); let L := max F ((R - b * Z) / Q)
    (∀ a, works a ↔ a ∈ Set.Ico L U) ∧
      ((∃ a, works a) ↔ (∀ i j, l i - u j < b * (m i - m j)) ∧ R < Q * U + b * Z) ∧
      (∀ y, (∃ a, works a ∧ bill a=y) ↔ y ∈ Set.Ico (Q * L + b * Z) (Q * U + b * Z)) := by
  classical
  intro Q Z bill works F U L
  have rev a : bill a=Q * a + b * Z := by
    dsimp [bill, Q, Z, charge, SeveranceReviewCalendar.cost]; simp_rw [mul_add]; rw [sum_add_distrib, sum_mul, mul_sum]
    congr 1; apply sum_congr rfl; intro i _; ring
  obtain ⟨i, _, ef⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty
    (fun i => l i - b * m i)
  obtain ⟨j, _, eu⟩ := exists_mem_eq_inf' (s := (univ : Finset I)) univ_nonempty
    (fun i => u i - b * m i)
  change F=l i - b * m i at ef; change U=u j - b * m j at eu
  have ge k : l k - b * m k ≤ F := le_sup' (fun i => l i - b * m i) (mem_univ k)
  have le k : U ≤ u k - b * m k := inf'_le (fun i => u i - b * m i) (mem_univ k)
  have char a : works a ↔ a ∈ Set.Ico L U := by
    constructor
    · rintro ⟨h, fee⟩; rw [rev] at fee; dsimp only [Set.mem_Ico, L]; constructor
      · apply max_le
        · rw [ef]; have z := (h i).1; dsimp [charge, SeveranceReviewCalendar.cost] at z; linarith only [z]
        · apply (div_le_iff₀ volume).2; linarith only [fee]
      · rw [eu]; have z := (h j).2; dsimp [charge, SeveranceReviewCalendar.cost] at z; linarith only [z]
    · rintro ⟨lo, hi⟩; have aF := (le_max_left F ((R - b * Z) / Q)).trans lo
      have aR := (div_le_iff₀ volume).1 ((le_max_right F ((R - b * Z) / Q)).trans lo)
      refine ⟨?_, by rw [rev]; linarith only [aR]⟩; intro k; dsimp [charge, SeveranceReviewCalendar.cost]
      constructor <;> linarith only [ge k, le k, aF, hi]
  refine ⟨char, ?_, ?_⟩
  · constructor
    · rintro ⟨a, ok⟩; obtain ⟨lo, hi⟩ := (char a).1 ok
      have cut : L < U := lo.trans_lt hi
      have fU := (le_max_left F ((R - b * Z) / Q)).trans_lt cut
      have rU := (div_lt_iff₀ volume).1 ((le_max_right F ((R - b * Z) / Q)).trans_lt cut)
      exact ⟨fun i j => by linarith only [ge i, le j, fU], by linarith only [rU]⟩
    · rintro ⟨sep, fund⟩; refine ⟨L, (char L).2 ⟨le_rfl, max_lt ?_ ?_⟩⟩
      · rw [ef, eu]; linarith only [sep i j]
      · apply (div_lt_iff₀ volume).2; linarith only [fund]
  · intro y; constructor
    · rintro ⟨a, ok, rfl⟩; rw [rev]; obtain ⟨z, t⟩ := (char _).1 ok
      exact ⟨by linarith only [mul_le_mul_of_nonneg_left z volume.le],
        by linarith only [mul_lt_mul_of_pos_left t volume]⟩
    · rintro ⟨lo, hi⟩; let a := (y - b * Z) / Q
      have eq : a * Q=y - b * Z := div_mul_cancel₀ _ volume.ne'
      refine ⟨a, (char _).2 ⟨?_, ?_⟩, by rw [rev]; linarith only [eq]⟩
      · apply le_of_mul_le_mul_right (a := Q) _ volume; linarith only [lo, eq]
      · apply (div_lt_iff₀ volume).2; linarith only [hi]

end MathlibExt.GameTheory.LeaseSurrenderIndex
