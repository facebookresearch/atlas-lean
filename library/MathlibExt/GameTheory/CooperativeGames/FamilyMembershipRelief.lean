/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Equal facility bills with a joint family registration -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FamilyMembershipRelief
open Finset

/-- **First visitor's expected facility bill with separate registrations.** The facility
costs $C$ when used and is divided equally among attending accounts. The first visitor
attends with probability $p$ and both family visitors attend with probability $z$. The
number $k_i$ of outside attendees has a finite law with masses $m_i$, independent of the
pair's joint status. Family members' attendance need not be independent of each other.
A lone family visitor divides the bill with $k_i$ outsiders; when both come, each divides
it with those outsiders and the other visitor.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 8.2.1, p. 157, uses equal shares of a
fixed cost. The attendance-contingent account is defined here. -/
def own {I : Type*} [Fintype I] (m : I → ℝ) (k : I → ℕ) (C p z : ℝ) :=
  ∑ i, m i * ((p - z) * C / (k i + 1 : ℝ) + z * C / (k i + 2 : ℝ))

/-- **A joint registration saves at most one sixth of the bill on joint visits.** Let
$C>0$. As in `own`, let the outsider count have a finite law independent of the joint attendance
status of the two visitors. Let $p,q,z$ describe their attendances with nonnegative probabilities
for all four outcomes and $z>0$. Registering together
charges one account whenever at least one visitor attends. The difference between their original
expected bills is independent of $z$. Their pooled saving is $Cz$ times the mean of
$k/((k+1)(k+2))$. It is zero exactly when no outsider attends on any positive-mass state, and
reaches $Cz/6$ exactly when every such state has one or two outsiders. Otherwise the saving lies
strictly below the upper bound. For a known outside attendance law with positive mean relief,
savings recover $z$ without assuming independence of the two visitors.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 8.2.1, p. 157, concerns payments by
facility users. Joint registration, sharp relief and its equality cases are derived here. -/
theorem pooling {I : Type*} [Fintype I] (m : I → ℝ) (mass : ∀ i, 0 ≤ m i)
    (total : ∑ i, m i = 1) (k : I → ℕ) (C p q z : ℝ) (price : 0 < C) (joint : 0 < z)
    (first : z ≤ p) (second : z ≤ q) (either : p + q - z ≤ 1) :
    let A := ∑ i, m i / (k i + 1 : ℝ)
    let scale := fun n : ℕ => (n : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))
    let S := ∑ i, m i * scale (k i); let shared := C * (p + q - z) * A
    let saving := own m k C p z + own m k C q z - shared
    0 ≤ shared ∧ shared ≤ C ∧ own m k C p z - own m k C q z=C * (p - q) * A ∧
      saving=C * z * S ∧ saving ∈ Set.Icc 0 (C * z / 6) ∧
      (saving=0 ↔ ∀ i, 0 < m i → k i=0) ∧
      (saving=C * z / 6 ↔ ∀ i, 0 < m i → k i=1 ∨ k i=2) ∧ (0 < S → z=saving / (C * S)) := by
  intro A scale S shared saving
  have coef n : scale n ∈ Set.Icc 0 (1 / 6) ∧ (scale n=0 ↔ n=0) ∧
      (scale n=1 / 6 ↔ n=1 ∨ n=2) := by
    have den : 0 < ((n : ℝ) + 1) * (n + 2) := by positivity
    have eq : scale n * (((n : ℝ) + 1) * (n + 2))=n := div_mul_cancel₀ _ den.ne'
    have poly : 0 ≤ ((n : ℝ) - 1) * (n - 2) := by
      rcases n with _|n
      · norm_num
      · rcases n with _|n
        · norm_num
        · push_cast; apply mul_nonneg <;> linarith only [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨⟨div_nonneg (Nat.cast_nonneg _) den.le,
      (div_le_iff₀ den).2 (by linarith only [poly])⟩, ?_, ?_⟩
    · dsimp [scale]; simp [den.ne']
    · constructor
      · intro h; have roots : ((n : ℝ) - 1) * (n - 2)=0 := by rw [h] at eq; linarith only [eq]
        rcases mul_eq_zero.mp roots with a|b
        · exact Or.inl (by exact_mod_cast sub_eq_zero.mp a)
        · exact Or.inr (by exact_mod_cast sub_eq_zero.mp b)
      · rintro (rfl|rfl) <;> norm_num [scale]
  have mean p0 : own m k C p0 z=C * p0 * A-∑ i, m i * (z * C / (((k i : ℝ) + 1) * (k i + 2))) := by
    dsimp [own, A]; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    field_simp; ring
  have diff : saving=C * z * S := by
    dsimp [saving, shared, S, A, own, scale]
    rw [mul_sum, mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; field_simp; ring
  have ab : A ∈ Set.Icc 0 1 := by
    refine ⟨sum_nonneg (fun i _ => div_nonneg (mass i) (by positivity)), ?_⟩; rw [← total]
    apply sum_le_sum; intro i _
    exact div_le_self (mass i) (by linarith only [Nat.cast_nonneg (α := ℝ) (k i)])
  have factor := mul_pos price joint
  have np i := mul_nonneg (mass i) (coef (k i)).1.1
  have rest i := mul_nonneg (mass i) (sub_nonneg.mpr (coef (k i)).1.2)
  have slack : ∑ i, m i * (1 / 6 - scale (k i))=1 / 6 - S := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,← sum_mul, total, one_mul]
  have low : 0 ≤ S := sum_nonneg (fun i _ => np i)
  have high : S ≤ 1 / 6 := by
    have t := sum_nonneg (fun i (_ : i ∈ univ) => rest i); linarith only [t, slack]
  have zero {f : I → ℝ} (n : ∀ i, 0 ≤ f i) : (∑ i, m i * f i)=0 ↔ ∀ i, 0 < m i → f i=0 := by
    rw [sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) => mul_nonneg (mass i) (n i))]; constructor
    · intro a i pos; exact (mul_eq_zero.mp (a i (mem_univ i))).resolve_left pos.ne'
    · intro a i _; rcases eq_or_lt_of_le (mass i) with h | h
      · rw [← h, zero_mul]
      · rw [a i h, mul_zero]
  have ph : 0 ≤ p + q - z := by linarith
  refine ⟨mul_nonneg (mul_nonneg price.le ph) ab.1, ?_, ?_, diff, ?_, ?_, ?_, ?_⟩
  · dsimp [shared]; have a := mul_le_mul_of_nonneg_left ab.2 (mul_nonneg price.le ph)
    nlinarith only [a, mul_nonneg price.le (sub_nonneg.mpr either)]
  · rw [mean, mean]; ring
  · rw [diff]; exact ⟨mul_nonneg factor.le low,
      by linarith only [mul_le_mul_of_nonneg_left high factor.le]⟩
  · rw [diff, mul_eq_zero, or_iff_right factor.ne', zero (fun i => (coef (k i)).1.1)]
    constructor <;> intro a i pos
    · exact (coef _).2.1.mp (a i pos)
    · exact (coef _).2.1.mpr (a i pos)
  · have eq : saving=C * z / 6 ↔ (∑ i, m i * (1 / 6 - scale (k i)))=0 := by
      rw [slack, diff]; constructor
      · intro h; apply mul_left_cancel₀ factor.ne'; linarith only [h]
      · intro h; linarith only [show C * z * (1 / 6 - S)=0 by rw [h, mul_zero]]
    rw [eq, zero (fun i => sub_nonneg.mpr (coef (k i)).1.2)]; constructor <;> intro a i pos
    · exact (coef _).2.2.mp (by linarith only [a i pos])
    · have eq := (coef _).2.2.mpr (a i pos); linarith only [eq]
  · intro pos; rw [diff]; field_simp [price.ne', pos.ne']

end MathlibExt.GameTheory.FamilyMembershipRelief
