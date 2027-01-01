/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Data.Fintype.Lattice

/-!
# Minimizing the number of cycles in a product

Minimize the number of cycles of `c * t` by varying `c` within a symmetric
conjugacy class. Conjugating by a swap gives two swaps on the product.
At a minimum the two swaps cannot both join cycles. If `c` takes a letter
to a different cycle of the product, this rules out a third cycle.
-/

public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "κ" => MetaMathlibExt.cycleQuotientCount

omit [Fintype α] in
private theorem change (c t : Equiv.Perm α) (x y : α) :
    (Equiv.swap x y * c * (Equiv.swap x y)⁻¹) * t =
      Equiv.swap x y * (Equiv.swap (c x) (c y) * (c * t)) := by
  rw [Equiv.swap_inv, mul_assoc (Equiv.swap x y), Equiv.mul_swap_eq_swap_mul]
  simp only [mul_assoc]

private theorem no_double_join (c d : Equiv.Perm α)
    (h : ∀ x y, κ d ≤ κ (Equiv.swap x y * (Equiv.swap (c x) (c y) * d)))
    (x y : α) (hd : ¬ d.SameCycle (c x) (c y)) :
    d.SameCycle x y ∨ (d.SameCycle x (c x) ∧ d.SameCycle (c y) y) ∨
      (d.SameCycle x (c y) ∧ d.SameCycle (c x) y) := by
  have hs : (Equiv.swap (c x) (c y) * d).SameCycle x y := by
    by_contra hn
    have h₁ := MetaMathlibExt.cycleQuotientCount_swap_mul_of_not_sameCycle hd
    have h₂ := MetaMathlibExt.cycleQuotientCount_swap_mul_of_not_sameCycle hn
    have h₃ := h x y
    omega
  change Equiv.Perm.SameCycle.setoid _ x y at hs
  rw [MetaMathlibExt.sameCycle_setoid_swap_mul_of_not_sameCycle hd] at hs
  exact MetaMathlibExt.sup_sameCycle_setoid_swap_iff.mp hs

-- Write q for the projection onto product cycles. If q x ≠ q (c x)
-- and y lies in a third cycle, use the pairs (x,y), (x,c⁻¹ y), (y,c⁻¹ y).
omit [Fintype α] [DecidableEq α] in
private theorem two_values {β : Type*} (q : α → β) (c : Equiv.Perm α)
    (h : ∀ x y, q (c x) ≠ q (c y) → q x = q y ∨
      (q x = q (c x) ∧ q (c y) = q y) ∨ (q x = q (c y) ∧ q (c x) = q y))
    (x : α) (hx : q x ≠ q (c x)) (y : α) : q y = q x ∨ q y = q (c x) := by
  obtain ⟨z, hz⟩ := c.surjective y
  have h₁ := h x y
  have h₂ := h x z
  have h₃ := h y z
  grind

private theorem minimum_bound (c d : Equiv.Perm α)
    (h : ∀ x y, κ d ≤ κ (Equiv.swap x y * (Equiv.swap (c x) (c y) * d))) :
    κ d ≤ max 2 (κ c) := by
  by_cases hc : ∀ x, d.SameCycle x (c x)
  · exact le_max_of_le_right (MetaMathlibExt.natCard_quotient_le_of_le
      (MetaMathlibExt.sameCycle_setoid_le_iff.mpr hc))
  push Not at hc
  obtain ⟨x, hx⟩ := hc
  let q := Quotient.mk (Equiv.Perm.SameCycle.setoid d)
  have eq (u v : α) : q u = q v ↔ d.SameCycle u v := Quotient.eq
  have hall := two_values q c (by simp only [ne_eq, eq]; exact no_double_join c d h)
    x (mt (eq _ _).mp hx)
  let f : Bool → Quotient (Equiv.Perm.SameCycle.setoid d) :=
    fun b => if b then q x else q (c x)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective a
    rcases hall y with he | he
    · exact ⟨true, he.symm⟩
    · exact ⟨false, he.symm⟩
  apply le_max_of_le_left
  exact (Nat.card_le_card_of_surjective f hf).trans (by simp)

omit [DecidableEq α] in
private theorem conjugate_count (c u : Equiv.Perm α) : κ (u * c * u⁻¹) = κ c := by
  classical
  simp only [MetaMathlibExt.cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints,
    Equiv.Perm.cycleType_conj]

omit [DecidableEq α] in
/-- For permutations `c, t` of a finite set there is a conjugate of `c`
whose product on the right by `t` has at most the larger of two and the
cycle count of `c`, including fixed points. -/
theorem minimize (c t : Equiv.Perm α) :
    ∃ u : Equiv.Perm α, κ (u * c * u⁻¹ * t) ≤ max 2 (κ c) := by
  classical
  obtain ⟨u, hu⟩ := Finite.exists_min (fun u : Equiv.Perm α => κ (u * c * u⁻¹ * t))
  refine ⟨u, ?_⟩
  rw [← conjugate_count c u]
  apply minimum_bound
  intro x y
  rw [← change]
  simpa only [mul_inv_rev, mul_assoc] using hu (Equiv.swap x y * u)

private theorem swap_bound (f : Equiv.Perm α) {x y : α} (h : x ≠ y) :
    κ (Equiv.swap x y * f) ≤ κ f + 1 := by
  simpa only [Equiv.swap_mul_self_mul] using
    MetaMathlibExt.cycleQuotientCount_le_swap_mul_add_one
      (τ := Equiv.swap x y) ⟨x, y, h, rfl⟩ (Equiv.swap x y * f)

/-- For permutations `c, t` of a finite set with at least two elements, some even
permutation `u` makes the number of cycles of `u * c * u⁻¹ * t` at most two plus
the larger of two and the cycle count of `c`, including fixed points. -/
theorem minimize_even [Nontrivial α] (c t : Equiv.Perm α) :
    ∃ u : Equiv.Perm α, Equiv.Perm.sign u = 1 ∧
      κ (u * c * u⁻¹ * t) ≤ max 2 (κ c) + 2 := by
  obtain ⟨u, hu⟩ := minimize c t
  rcases Int.units_eq_one_or (Equiv.Perm.sign u) with he | he
  · exact ⟨u, he, by omega⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨Equiv.swap x y * u, by rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, he]; simp, ?_⟩
  let f := u * c * u⁻¹
  have h' : Equiv.swap x y * u * c * (Equiv.swap x y * u)⁻¹ =
      Equiv.swap x y * f * (Equiv.swap x y)⁻¹ := by simp only [f, mul_inv_rev, mul_assoc]
  rw [h', change]
  exact (swap_bound _ hxy).trans
    (Nat.succ_le_succ ((swap_bound _ (f.injective.ne hxy)).trans (Nat.succ_le_succ hu)))

end MathlibExt.GroupTheory.SparseCycleProduct
