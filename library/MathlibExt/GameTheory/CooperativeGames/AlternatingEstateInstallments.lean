/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Alternating priority when the available estate is unknown -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AlternatingEstateInstallments
open Finset

/-- **Turning balances for an alternating settlement of two claims.** Assume $0<a<1$
and normalize the full estate to one. The first creditor is owed fraction $a$ and the
second $1-a$.
As funds arrive, pay first then second in each of $n+1$ rounds. Discrepancy means
first-creditor cash paid less $a$ times total cash paid so far. Record its highs $h$
after each first-creditor installment and its internal lows $l$ after second-creditor
installments. The initial and final discrepancies are zero. Rises divided by $1-a$
and falls divided by $a$ give the respective installment amounts. Nonnegative amounts
and total first-creditor payment $a$ give the following conditions; the same total
fall automatically pays the second claim. Zero installments are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns division
of a common amount. The alternating priority and unknown estate are specified here. -/
def schedule (n : ℕ) (a : ℝ) (h : Fin (n + 1) → ℝ) (l : Fin n → ℝ) :=
  0≤h 0 ∧ 0≤h (Fin.last n) ∧ (∀ i, l i≤h i.castSucc ∧ l i≤h i.succ) ∧
    (∑ i, h i) - (∑ i, l i)=a * (1 - a)

/-- **Alternating priority has an exact error price even with arbitrarily unequal claims.**
Let $0<a<1$, and allow $n+1$ installments per creditor, always alternating from
the first creditor to the second. At every possible realized estate compare the
actual first payment total with its proportional recovery (the second error is its
negative). The smallest uniform absolute error is $E=a(1-a)/(2n+1)$. The only way
to attain it is to alternate discrepancies $+E,-E$ at the internal switches,
starting and ending at zero. This fixes each installment amount. The error between
switches varies linearly and cannot exceed the larger endpoint error; stopping
exactly at a switch is permitted. This includes one installment apiece when $n=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns a division
between two parties. The price of limited priority changes is derived here. -/
theorem optimum (n : ℕ) (a : ℝ) (claim : a ∈ Set.Ioo 0 1) :
    let E := a * (1 - a) / (2 * n + 1)
    let safe := fun (h : Fin (n + 1) → ℝ) (l : Fin n → ℝ) (e : ℝ) => schedule n a h l ∧
      (∀ i,|h i|≤e) ∧ ∀ i,|l i|≤e
    (∀ e, (∃ h l, safe h l e) ↔ E≤e) ∧
      ∀ h l, safe h l E ↔ (∀ i, h i=E) ∧ ∀ i, l i= -E := by
  intro E safe; have den : (0 : ℝ)<2 * n + 1 := by positivity
  have ep : 0<E := div_pos (mul_pos claim.1 (sub_pos.mpr claim.2)) den
  have eq : E * (2 * n + 1)=a * (1 - a) := div_mul_cancel₀ _ den.ne'
  have examplePlan e (ee : E≤e) : safe (fun _ => E) (fun _ => -E) e := by
    refine ⟨⟨ep.le, ep.le, fun _ => ⟨by linarith, by linarith⟩, ?_⟩, ?_, ?_⟩
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
      nlinarith only [eq]
    · intro _; rwa [abs_of_pos ep]
    · intro _; rwa [abs_neg, abs_of_pos ep]
  have data h l e (ok : safe h l e) : E≤e ∧ (e=E → (∀ i, h i=E) ∧ ∀ i, l i= -E) := by
    obtain ⟨⟨_, _, _, amount⟩, hi, lo⟩ := ok
    have top i := (abs_le.mp (hi i)).2; have bot i := (abs_le.mp (lo i)).1
    have A := sum_le_sum (s := (univ : Finset (Fin (n + 1)))) (fun i _ => top i)
    have B := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => bot i)
    have H : (∑ _ : Fin (n + 1), e)=((n : ℝ) + 1) * e := by simp
    have L : (∑ _ : Fin n,-e)= -(n : ℝ) * e := by simp
    rw [H] at A; rw [L] at B; constructor
    · apply (div_le_iff₀ den).2; nlinarith only [A, B, amount]
    · rintro rfl
      have e1 : (∑ i, h i)=∑ _ : Fin (n + 1), E := by rw [H]; nlinarith only [eq, A, B, amount]
      have e2 : (∑ _ : Fin n,-E)=∑ i, l i := by rw [L]; nlinarith only [eq, A, B, amount]
      exact ⟨fun i => (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => top j)).1 e1 i (mem_univ i),
        fun i => ((sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => bot j)).1 e2 i (mem_univ i)).symm⟩
  refine ⟨fun e => ⟨fun ⟨h, l, ok⟩ => (data h l e ok).1, fun q => ⟨_, _, examplePlan e q⟩⟩, ?_⟩
  intro h l; constructor
  · intro ok; exact (data h l E ok).2 rfl
  · rintro ⟨hi, lo⟩; have hh : h=fun _ => E := funext hi; have ll : l=fun _ => -E := funext lo
    rw [hh, ll]; exact examplePlan E le_rfl

end MathlibExt.GameTheory.AlternatingEstateInstallments
