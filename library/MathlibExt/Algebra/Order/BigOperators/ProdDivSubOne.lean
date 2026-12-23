/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products of `p / (p - 1)` over distinct natural numbers

If `1 ≤ c` and the natural numbers in a finite set `T` are all at least `c + 1`, then the product
of `p / (p - 1)` over `p ∈ T` is at most `(c + #T) / c`. Listed in increasing order, the `j`-th
element of `T` is at least `c + j`, and the factors `(c + j) / (c + j - 1)` telescope.

## Main results

* `Finset.prod_natCast_div_natCast_sub_one_le`: this bound, in any linearly ordered field.
-/

@[expose] public section

namespace Finset

/-- **Products of `p / (p - 1)` over distinct natural numbers.** In a linearly ordered field `K`,
if `1 ≤ c` and every element of the finite set `T` of natural numbers is at least `c + 1`, then
`∏ p ∈ T, p / (p - 1) ≤ (c + #T) / c`. -/
theorem prod_natCast_div_natCast_sub_one_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (T : Finset ℕ) (c : ℕ) (hc : 1 ≤ c) (hT : ∀ p ∈ T, c + 1 ≤ p) :
    (∏ p ∈ T, ((p : K) / ((p : K) - 1))) ≤ ((c + T.card : ℕ) : K) / (c : K) := by
  classical
  suffices h : ∀ U : Finset ℕ, (∀ p ∈ U, c + 1 ≤ p) →
      (∏ p ∈ U, ((p : K) / ((p : K) - 1))) ≤ ((c + U.card : ℕ) : K) / (c : K)
    from h T hT
  intro U
  refine Finset.induction_on_max U ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.card_empty]
    simp only [add_zero]
    have hcK0 : (c : K) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    rw [div_self hcK0]
  · intro a s hall IH hU
    have hsT : ∀ p ∈ s, c + 1 ≤ p := fun p hp => hU p (Finset.mem_insert_of_mem hp)
    have hIH := IH hsT
    have ha_le : c + 1 ≤ a := hU a (Finset.mem_insert_self a s)
    have ha_notin : a ∉ s := by
      intro hm; exact absurd (hall a hm) (lt_irrefl a)
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha_notin
    have hsub : s ⊆ Finset.Ico (c + 1) a := by
      intro x hx
      simp only [Finset.mem_Ico]
      exact ⟨hsT x hx, hall x hx⟩
    have hcle : s.card ≤ a - (c + 1) := by
      calc s.card ≤ (Finset.Ico (c + 1) a).card := Finset.card_le_card hsub
        _ = a - (c + 1) := Nat.card_Ico _ _
    have hmj : c + s.card + 1 ≤ a := by omega
    have hcardKm : c + (s.card + 1) = c + s.card + 1 := by omega
    rw [Finset.prod_insert ha_notin, hcard, hcardKm]
    have hcK : (0 : K) < (c : K) := by exact_mod_cast (by omega : 0 < c)
    have hjK : (0 : K) ≤ (s.card : K) := Nat.cast_nonneg _
    have haK2 : (2 : K) ≤ (a : K) := by exact_mod_cast (by omega : 2 ≤ a)
    have hcc2 : ((c + s.card : ℕ) : K) = (c : K) + (s.card : K) := by push_cast; ring
    have hBp : ((c + s.card + 1 : ℕ) : K) = ((c + s.card : ℕ) : K) + 1 := by push_cast; ring
    have hmjK : ((c + s.card + 1 : ℕ) : K) ≤ (a : K) := by exact_mod_cast hmj
    have hmono : (a : K) / ((a : K) - 1)
        ≤ ((c + s.card + 1 : ℕ) : K) / ((c + s.card : ℕ) : K) := by
      have h1 : (0 : K) < (a : K) - 1 := by linarith
      have h2 : (0 : K) < ((c + s.card : ℕ) : K) := by
        rw [hcc2]; linarith [hcK, hjK]
      rw [div_le_iff₀ h1, div_mul_eq_mul_div, le_div_iff₀ h2]
      nlinarith [hmjK, h1, h2, hBp]
    have hpos1 : (0 : K) ≤ ∏ p ∈ s, ((p : K) / ((p : K) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      apply div_nonneg (Nat.cast_nonneg _)
      have hple : c + 1 ≤ p := hsT p hp
      have h1p : (1 : K) ≤ (p : K) := by exact_mod_cast (by omega : 1 ≤ p)
      linarith
    have hposB : (0 : K) ≤ ((c + s.card + 1 : ℕ) : K) / ((c + s.card : ℕ) : K) := by
      apply div_nonneg (Nat.cast_nonneg _)
      have hlt : (0 : K) ≤ ((c + s.card : ℕ) : K) := by rw [hcc2]; linarith [hcK, hjK]
      linarith
    have hnonneg : (0 : K) ≤ ((c + s.card : ℕ) : K) / (c : K) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hcK)
    calc ((a : K) / ((a : K) - 1)) * (∏ p ∈ s, ((p : K) / ((p : K) - 1)))
        ≤ (((c + s.card + 1 : ℕ) : K) / ((c + s.card : ℕ) : K))
            * (((c + s.card : ℕ) : K) / (c : K)) :=
          mul_le_mul hmono hIH hpos1 hposB
      _ = ((c + s.card + 1 : ℕ) : K) / (c : K) := by
          have h2ne : ((c + s.card : ℕ) : K) ≠ 0 := by
            have hlt : (0 : K) < ((c + s.card : ℕ) : K) := by rw [hcc2]; linarith [hcK, hjK]
            linarith
          field_simp

end Finset
