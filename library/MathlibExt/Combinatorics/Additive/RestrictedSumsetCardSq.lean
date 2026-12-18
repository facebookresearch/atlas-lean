/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sumset inequality for subsets of a sumset

For finite sets `A`, `B₁`, `B₂`, `S` in an abelian group with `S ⊆ B₁ + B₂`,
`#(S + A) ^ 2 ≤ #S * #(A + B₁) * #(A + B₂)`. Taking `S = B₁ + B₂` gives the
Gyarmati–Matolcsi–Ruzsa inequality `#(A + B₁ + B₂) ^ 2 ≤ #(B₁ + B₂) * #(A + B₁) * #(A + B₂)` in
every abelian group.

The proof shows a weaker bound with a constant factor `4` by a minimal-expansion argument, applies
it to the `n`-fold product sets, and lets `n → ∞` to remove the constant (tensor-power trick).

## Main results

* `Finset.card_add_sq_le_card_mul_card_add_mul_card_add`: the inequality.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace RestrictedSumset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma expansion_of_minimal (X B C : Finset G) (k : ℚ)
    (hmin : ∀ Y ⊆ X,
      ((X + B).card : ℚ) - k * X.card ≤ (Y + B).card - k * Y.card) :
    ((C + X + B).card : ℚ) ≤ k * (C + X).card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert c C hc ih =>
    let Y := X ∩ ({-c} + C + X)
    have hYX : Y ⊆ X := inter_subset_left
    have htranslate : {c} + Y = ({c} + X) ∩ (C + X) := by
      dsimp [Y]
      rw [add_assoc, singleton_add_inter]
      simp [← add_assoc, singleton_zero]
    have hcover :
        insert c C + X + B = (C + X + B) ∪ (({c} + X + B) \ ({c} + Y + B)) := by
      rw [insert_eq, union_comm, union_add, union_add]
      apply (sup_sdiff_eq_sup ?_).symm
      exact add_subset_add_right (by rw [htranslate]; exact inter_subset_right)
    have hsub : {c} + Y + B ⊆ {c} + X + B :=
      add_subset_add_right (add_subset_add_left hYX)
    have hcard :
        ((insert c C + X + B).card : ℚ) ≤
          (C + X + B).card + (X + B).card - (Y + B).card := by
      calc
        ((insert c C + X + B).card : ℚ)
            ≤ ((C + X + B).card : ℚ) + (({c} + X + B) \ ({c} + Y + B)).card := by
              rw [hcover]
              exact_mod_cast card_union_le (C + X + B) (({c} + X + B) \ ({c} + Y + B))
        _ = (C + X + B).card + (X + B).card - (Y + B).card := by
          rw [cast_card_sdiff hsub]
          simp only [add_assoc, card_singleton_add]
          ring
    have hbase :
        ((insert c C + X).card : ℚ) = (C + X).card + X.card - Y.card := by
      rw [insert_eq, union_add, cast_card_union, ← htranslate]
      simp only [card_singleton_add]
      ring
    calc
      ((insert c C + X + B).card : ℚ)
          ≤ k * (C + X).card + (k * X.card - k * Y.card) := by
            linarith [hmin Y hYX]
      _ = k * (insert c C + X).card := by rw [hbase]; ring

private lemma linear_bound (A B₁ B₂ S : Finset G) (hS : S ⊆ B₁ + B₂)
    (k : ℚ) (hk : 0 ≤ k) :
    k * ((S + A).card : ℚ) ≤
      k ^ 2 * (A + B₂).card + S.card * (A + B₁).card := by
  obtain ⟨X, hXA, hmin⟩ := exists_min_image A.powerset
    (fun X : Finset G => ((X + B₁).card : ℚ) - k * X.card)
    ⟨∅, mem_powerset.mpr (empty_subset A)⟩
  have hXA : X ⊆ A := mem_powerset.mp hXA
  have hlocal : ∀ Y ⊆ X,
      ((X + B₁).card : ℚ) - k * X.card ≤ (Y + B₁).card - k * Y.card :=
    fun Y hY => hmin Y (mem_powerset.mpr (hY.trans hXA))
  have hext := expansion_of_minimal X B₁ B₂ k hlocal
  have hSX : ((S + X).card : ℚ) ≤ k * (A + B₂).card := by
    calc
      ((S + X).card : ℚ) ≤ (B₂ + X + B₁).card := by
        apply Nat.cast_le.mpr
        apply card_le_card
        simpa only [add_assoc, add_left_comm, add_comm] using
          (add_subset_add_right hS : S + X ⊆ (B₁ + B₂) + X)
      _ ≤ k * (B₂ + X).card := hext
      _ ≤ k * (A + B₂).card := by
        apply mul_le_mul_of_nonneg_left _ hk
        apply Nat.cast_le.mpr
        apply card_le_card
        simpa only [add_comm] using (add_subset_add_left hXA : B₂ + X ⊆ B₂ + A)
  have hrem : k * ((A \ X).card : ℚ) ≤ (A + B₁).card := by
    have hm := hmin A (mem_powerset_self A)
    have hnonneg : (0 : ℚ) ≤ (X + B₁).card := Nat.cast_nonneg _
    rw [cast_card_sdiff hXA]
    nlinarith only [hm, hnonneg]
  have hsplit :
      ((S + A).card : ℚ) ≤ k * (A + B₂).card + S.card * (A \ X).card := by
    calc
      ((S + A).card : ℚ) ≤ (S + X).card + (S + (A \ X)).card := by
        have heq : S + A = (S + X) ∪ (S + (A \ X)) := by
          rw [← add_union, union_sdiff_of_subset hXA]
        rw [heq]
        exact_mod_cast card_union_le (S + X) (S + (A \ X))
      _ ≤ k * (A + B₂).card + S.card * (A \ X).card := by
        have htriv : ((S + (A \ X)).card : ℚ) ≤ S.card * (A \ X).card := by
          exact_mod_cast (card_add_le (s := S) (t := A \ X))
        linarith
  calc
    k * ((S + A).card : ℚ)
        ≤ k * (k * (A + B₂).card + S.card * (A \ X).card) :=
          mul_le_mul_of_nonneg_left hsplit hk
    _ = k ^ 2 * (A + B₂).card + S.card * (k * (A \ X).card) := by ring
    _ ≤ k ^ 2 * (A + B₂).card + S.card * (A + B₁).card := by
      have h := mul_le_mul_of_nonneg_left hrem (show (0 : ℚ) ≤ S.card from Nat.cast_nonneg _)
      linarith only [h]

private lemma bound_with_four (A B₁ B₂ S : Finset G) (hS : S ⊆ B₁ + B₂) :
    ((S + A).card : ℚ) ^ 2 ≤
      4 * S.card * (A + B₁).card * (A + B₂).card := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  obtain rfl | hB₂ := B₂.eq_empty_or_nonempty
  · have hSE : S = ∅ := by simpa using hS
    simp [hSE]
  have hb : (0 : ℚ) < (A + B₂).card := by
    exact_mod_cast (hA.add hB₂).card_pos
  let k : ℚ := (S + A).card / (2 * (A + B₂).card)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hlin := linear_bound A B₁ B₂ S hS k hk
  have hk_eq : k * (2 * (A + B₂).card) = ((S + A).card : ℚ) := by
    dsimp [k]
    exact div_mul_cancel₀ _ (by positivity)
  have hm := mul_le_mul_of_nonneg_left hlin (le_of_lt (mul_pos (by norm_num : (0 : ℚ) < 4) hb))
  nlinarith only [hm, hk_eq, sq_nonneg (2 * k * (A + B₂).card - (S + A).card)]

private lemma le_of_power_bounds (x y : ℚ) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x ^ n ≤ 4 * y ^ n) : x ≤ y := by
  by_cases hy0 : y = 0
  · simpa [hy0] using h 1
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  by_contra hxy
  have hratio : 1 < x / y := (one_lt_div hypos).mpr (lt_of_not_ge hxy)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 : ℚ) hratio
  have hbound : (x / y) ^ n ≤ 4 := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hypos n)).mpr (h n)
  exact (not_lt_of_ge hbound) hn

end RestrictedSumset

namespace Finset

/-- If `S ⊆ B₁ + B₂` in an abelian group, then `#(S + A) ^ 2 ≤ #S * #(A + B₁) * #(A + B₂)`. -/
theorem card_add_sq_le_card_mul_card_add_mul_card_add {G : Type*} [AddCommGroup G]
    [DecidableEq G] (A B₁ B₂ S : Finset G) (hS : S ⊆ B₁ + B₂) :
    (S + A).card ^ 2 ≤ S.card * (A + B₁).card * (A + B₂).card := by
  have hpowers : ∀ n : ℕ,
      (((S + A).card : ℚ) ^ 2) ^ n ≤
        4 * ((S.card : ℚ) * (A + B₁).card * (A + B₂).card) ^ n := by
    intro n
    have hsub : Fintype.piFinset (fun _ : Fin n => S) ⊆
        Fintype.piFinset (fun _ : Fin n => B₁) +
          Fintype.piFinset (fun _ : Fin n => B₂) := by
      rw [← Fintype.piFinset_add]
      exact Fintype.piFinset_subset _ _ (fun _ => hS)
    have hb := RestrictedSumset.bound_with_four
      (Fintype.piFinset (fun _ : Fin n => A))
      (Fintype.piFinset (fun _ : Fin n => B₁))
      (Fintype.piFinset (fun _ : Fin n => B₂))
      (Fintype.piFinset (fun _ : Fin n => S)) hsub
    simp only [← Fintype.piFinset_add, Fintype.card_piFinset_const, Nat.cast_pow] at hb
    simpa only [← pow_mul, mul_pow, Nat.mul_comm, mul_assoc] using hb
  have hq := RestrictedSumset.le_of_power_bounds
    (((S + A).card : ℚ) ^ 2)
    ((S.card : ℚ) * (A + B₁).card * (A + B₂).card) (by positivity) hpowers
  exact_mod_cast hq

end Finset
