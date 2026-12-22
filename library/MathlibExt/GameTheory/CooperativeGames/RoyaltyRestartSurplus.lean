/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Restarting trade by pooling complementary license royalties -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RoyaltyRestartSurplus
open Finset

/-- **Joint royalty revenue after a voluntary reduction.** Every license is indispensable.
Demand is the positive part of $A$ minus the total of the unit royalties. A coalition may
reduce its own charges, redistribute its receipts internally, and leave all outside terms
unchanged. With outsiders collecting total royalty $o$ per unit and insiders collecting
$z$, the coalition receives $z\max(0,A-o-z)$ in total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
changes. The coalition revenue from complementary licenses is defined here. -/
def joint (A o z : ℝ) := z * max 0 (A - o - z)

/-- **Profitable rescue coalitions, their surplus, and loss of a member.** Start at a
nonnegative royalty vector at which there are no sales. Write $g$ for total royalties
less the demand intercept. A coalition with original total $R$ can earn positive revenue
by reducing its own charges exactly when $R>g$. Its greatest joint revenue is
$[\max(0,R-g)]^2/4$, attained, for $R>g$, exactly at revised insider total $(R-g)/2$.
Every feasible cut yields zero for $R≤g$. A rescuing coalition is inclusion-minimal
exactly when removal of each one of its royalties brings its total back to at most $g$.
The formula also prices the surplus lost by excluding any specified member, even if trade
can still be restored. Unilateral and coalitional restart are not identified with each other.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, is a unilateral test.
The transferable coalition surplus and minimal-rescue conditions are proved here. -/
theorem rescue {I : Type*} [Fintype I] [DecidableEq I] (r : I → ℝ) (A : ℝ) (nn : ∀ i, 0 ≤ r i)
    (off : A ≤ ∑ i, r i) :
    let R := fun S : Finset I => ∑ i ∈ S, r i; let g := (∑ i, r i) - A
    let legal := fun (S : Finset I) (q : I → ℝ) =>
      (∀ i ∈ S, q i ∈ Set.Icc 0 (r i)) ∧ ∀ i ∉ S, q i=r i
    let take := fun (S : Finset I) (q : I → ℝ) => joint A ((∑ i, r i) - R S) (∑ i ∈ S, q i)
    let V := fun S => (max 0 (R S - g)) ^ 2 / 4
    (∀ S, IsGreatest {v | ∃ q, legal S q ∧ take S q=v} (V S) ∧ (0 < V S ↔ g < R S) ∧
      ∀ q, legal S q → (take S q=V S ↔ R S ≤ g ∨ (∑ i ∈ S, q i)=(R S - g) / 2)) ∧
      (∀ S, 0 < V S → ((∀ T, T ⊂ S → V T=0) ↔ ∀ i ∈ S, R S - r i ≤ g)) ∧
      ∀ S i, i ∈ S → V S - V (S.erase i)=
        ((max 0 (R S - g)) ^ 2 - (max 0 (R S - g - r i)) ^ 2) / 4 := by
  classical
  intro R g legal take V
  have gn : 0 ≤ g := sub_nonneg.mpr off
  have inc (S T : Finset I) (sub : S ⊆ T) : R S ≤ R T :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)
  have zero S : V S=0 ↔ R S ≤ g := by
    dsimp [V]; rcases le_or_gt (R S) g with h | h
    · simp [h]
    · simp [max_eq_right (sub_pos.mpr h).le, h.not_ge, sub_ne_zero.mpr h.ne']
  have del S i (mem : i ∈ S) : R (S.erase i)=R S - r i := by
    have eq := sum_erase_add S r mem; change _=R S at eq; dsimp [R] at *; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro S; let D := R S - g
    have paid q : take S q=(∑ i ∈ S, q i) * max 0 (D-∑ i ∈ S, q i) := by
      dsimp [take, joint, D, g]; congr 2; ring
    have bound q (ok : legal S q) : take S q ≤ V S ∧
        (take S q=V S ↔ R S ≤ g ∨ (∑ i ∈ S, q i)=D / 2) := by
      let z := ∑ i ∈ S, q i; have zn : 0 ≤ z := sum_nonneg (fun i h => (ok.1 i h).1)
      rw [paid]; change z * max 0 (D - z) ≤ (max 0 D) ^ 2 / 4 ∧ _
      change _ ∧ (z * max 0 (D - z)=(max 0 D) ^ 2 / 4 ↔ R S ≤ g ∨ z=D / 2)
      rcases le_or_gt (R S) g with small|big
      · have dz : D ≤ 0 := sub_nonpos.mpr small
        simp [max_eq_left dz, max_eq_left (by linarith : D - z ≤ 0), small]
      · have dp : 0 < D := sub_pos.mpr big; rw [max_eq_right dp.le]
        simp only [big.not_ge, false_or]
        rcases le_or_gt z D with h | h
        · rw [max_eq_right (sub_nonneg.mpr h)]; refine ⟨by nlinarith [sq_nonneg (2 * z - D)], ?_⟩
          constructor
          · intro eq; by_contra ne
            have nonzero : 2 * z - D ≠ 0 := by intro zero; apply ne; linarith only [zero]
            nlinarith only [eq, sq_pos_of_ne_zero nonzero]
          · intro same; rw [same]; ring
        · rw [max_eq_left (by linarith : D - z ≤ 0), mul_zero]; constructor
          · positivity
          · constructor <;> intro e <;> nlinarith [sq_pos_of_pos dp]
    have att : ∃ q, legal S q ∧ take S q=V S := by
      rcases le_or_gt (R S) g with small|big
      · have ok : legal S r := ⟨fun i _ => ⟨nn i, le_rfl⟩, by simp⟩
        exact ⟨r, ok, (bound r ok).2.2 (.inl small)⟩
      · have rs := gn.trans_lt big; let t := D / (2 * R S)
        have nt : 0 ≤ t := div_nonneg (sub_nonneg.mpr big.le) (by linarith)
        have ut : t ≤ 1 := (div_le_one (by linarith)).2 (by dsimp [D]; linarith)
        let q := fun i => if i ∈ S then t * r i else r i
        have ok : legal S q := by
          refine ⟨?_, fun i hi => by simp [q, hi]⟩; intro i hi; simp only [q, hi, ite_true]
          exact ⟨mul_nonneg nt (nn i), (mul_le_mul_of_nonneg_right ut (nn i)).trans_eq (one_mul _)⟩
        refine ⟨q, ok, (bound q ok).2.2 (.inr ?_)⟩
        have eq := sum_congr (s₁ := S) rfl (fun i (hi : i ∈ S) => show q i=t * r i by simp [q, hi])
        rw [eq,← mul_sum]; change (D / (2 * R S)) * R S=D / 2; field_simp
    refine ⟨⟨att, by rintro _ ⟨q, ok, rfl⟩; exact (bound q ok).1⟩, ?_, fun q h => (bound q h).2⟩
    have nv : 0 ≤ V S := by dsimp [V]; positivity
    constructor
    · intro h; by_contra! small; linarith [(zero S).2 small]
    · intro h; exact lt_of_le_of_ne nv (Ne.symm (fun e => h.not_ge ((zero S).1 e)))
  · intro S _; constructor
    · intro all i hi; rw [← del S i hi]; exact (zero _).1 (all _ (erase_ssubset hi))
    · intro all T st; obtain ⟨i, hi, absent⟩ := exists_of_ssubset st; apply (zero _).2
      have sub : T ⊆ S.erase i := by
        intro j h; exact mem_erase.mpr ⟨by rintro rfl; contradiction, st.le h⟩
      exact (inc _ _ sub).trans ((del S i hi).trans_le (all i hi))
  · intro S i hi; dsimp [V]; rw [del S i hi]; ring_nf

end MathlibExt.GameTheory.RoyaltyRestartSurplus
