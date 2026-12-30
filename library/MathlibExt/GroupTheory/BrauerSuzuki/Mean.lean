/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.Involutions
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Averaging over involution centralizers

Subtract the constant value on odd-order elements before counting. This removes the
contribution from every element for which uniqueness of the commuting involution fails.
-/

namespace BrauerSuzuki

open Finset

variable {G : Type*} [Group G] [Fintype G] {t : G}

open scoped Classical in
private lemma one_fiber (h : Involutions G t) (f : G → ℂ)
    (ho : ∀ x, Odd (orderOf x) → f x = 2) (x : G) :
    (∑ i : {u : G // orderOf u = 2}, if Commute (i : G) x then f x - 2 else 0) = f x - 2 := by
  rcases Nat.even_or_odd (orderOf x) with h2 | hodd
  · let i : {u : G // orderOf u = 2} :=
      ⟨x ^ (orderOf x / 2), orderOf_pow_orderOf_div (orderOf_pos x).ne' (even_iff_two_dvd.mp h2)⟩
    have hi : Commute (i : G) x := (Commute.refl x).pow_left _
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hj : ¬Commute (j : G) x := fun hj =>
        hji (Subtype.ext (h.unique j i j.2 i.2 (hj.pow_right _)))
      simp [hj]
    · simp
  · simp [ho x hodd]

open scoped Classical in
private lemma count_centralizers (h : Involutions G t) :
    (∑ i : {u : G // orderOf u = 2}, ∑ x : G, if Commute (i : G) x then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) := by
  let I := {u : G // orderOf u = 2}
  let σ (x : G) : I := ⟨x * t * x⁻¹, ((MulAut.conj x).orderOf_eq t).trans h.ord⟩
  calc
    _ = ∑ i : I, ∑ x : G, if σ x = i then (1 : ℂ) else 0 := by
      apply sum_congr rfl
      intro i _
      obtain ⟨a, ha⟩ := isConj_iff.mp (h.conj i i.2)
      apply Fintype.sum_equiv (Equiv.mulRight a)
      intro x
      have he : σ (x * a) = i ↔ Commute (i : G) x := by
        rw [Subtype.ext_iff]
        change x * a * t * (x * a)⁻¹ = i.val ↔ i.val * x = x * i.val
        rw [mul_inv_rev, mul_assoc x a, ← mul_assoc _ a⁻¹, mul_assoc x _ a⁻¹, ha,
          mul_inv_eq_iff_eq_mul, eq_comm]
      change _ = if σ (x * a) = i then (1 : ℂ) else 0
      simp only [he]
    _ = _ := by rw [sum_comm]; simp

open scoped Classical in
private lemma cancel_on_centralizer (f : G → ℂ) (i : G)
    (hn : ∀ x, Commute i x → f (i * x) = -f x) :
    (∑ x, if Commute i x then f x else 0) = 0 := by
  let F (x : G) := if Commute i x then f x else 0
  have he (x : G) : F (i * x) = -F x := by
    have hc : Commute i (i * x) ↔ Commute i x := by
      change i * (i * x) = i * x * i ↔ i * x = x * i
      rw [mul_assoc i x i, mul_right_inj]
    by_cases h : Commute i x
    · simp only [F, hc, h, ↓reduceIte, hn x h]
    · simp [F, hc, h]
  have hz : ∑ x, F x = ∑ x, -F x := by
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft i) _ _ (fun x => (he x).symm)
  rw [sum_neg_distrib] at hz
  change ∑ x, F x = 0
  linear_combination hz / 2

/-- In a finite group with the given involution data, a complex function equal to two on
odd-order elements and negated by translation by each involution on its centralizer sums
to zero. -/
public theorem sum_trace_eq_zero (h : Involutions G t) (f : G → ℂ)
    (ho : ∀ x, Odd (orderOf x) → f x = 2)
    (hn : ∀ i : G, orderOf i = 2 → ∀ x, Commute i x → f (i * x) = -f x) : ∑ x, f x = 0 := by
  classical
  have he : ∑ x, (f x - 2) = 0 - (Fintype.card G : ℂ) * 2 := by
    conv_lhs => arg 2; ext x; rw [← one_fiber h f ho x]
    rw [sum_comm, ← count_centralizers h, sum_mul]
    have hzero : (0 : ℂ) = ∑ _i : {u : G // orderOf u = 2}, (0 : ℂ) := by simp
    conv_rhs => lhs; rw [hzero]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    conv_rhs => lhs; rw [← cancel_on_centralizer f i (hn i i.2)]
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    split <;> simp
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at he
  exact sub_left_inj.mp he

end BrauerSuzuki
