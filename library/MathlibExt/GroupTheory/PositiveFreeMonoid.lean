/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Positive free generators from a nonnormal convex subgroup

Every bi-ordered group with a nonnormal convex subgroup contains a free monoid
on two generators greater than $1$.
-/

open FreeMonoid

namespace Subgroup

variable {G : Type*} [Group G]

private theorem lift_injective_of_disjoint (f : Bool → G)
    (h : ∀ u v, f false * lift f u ≠ f true * lift f v) : Function.Injective (lift f) := by
  have hne (b : Bool) (u : FreeMonoid Bool) : f b * lift f u ≠ 1 := by
    intro he
    cases b
    · exact h (u * of true) 1 (by simp [← mul_assoc, he])
    · exact h 1 (u * of false) (by simp [← mul_assoc, he])
  intro u v
  induction u using FreeMonoid.inductionOn' generalizing v with
  | one =>
    cases v using FreeMonoid.mulCasesOn with
    | one => exact fun _ ↦ rfl
    | of_mul b v =>
      intro he
      exact (hne b v (by simpa using he.symm)).elim
  | of_mul a u ih =>
    cases v using FreeMonoid.mulCasesOn with
    | one =>
      intro he
      exact (hne a u (by simpa using he)).elim
    | of_mul b v =>
      simp only [map_mul, lift_eval_of]
      intro he
      have hab : a = b := by
        cases a <;> cases b
        · rfl
        · exact (h u v he).elim
        · exact (h v u he.symm).elim
        · rfl
      subst b
      rw [ih (mul_left_cancel he)]

private theorem lift_injective_of_contraction (C : Subgroup G) {g x : G} (hx : x ∈ C)
    (hout : g * x * g⁻¹ ∉ C) (hcon : ∀ y ∈ C, g⁻¹ * y * g ∈ C) :
    Function.Injective (lift (fun b : Bool ↦ (if b then x else 1) * g⁻¹)) := by
  let d : Bool → G := fun b ↦ if b then x else 1
  let f : Bool → G := fun b ↦ d b * g⁻¹
  have hd (b) : d b ∈ C := by cases b <;> simp [d, hx]
  have hcoset (u v : FreeMonoid Bool) (hlen : u.toList.length = v.toList.length) :
      lift f u * (lift f v)⁻¹ ∈ C := by
    induction u using FreeMonoid.inductionOn' generalizing v with
    | one => cases v using FreeMonoid.mulCasesOn <;> simp at hlen ⊢
    | of_mul a u ih =>
      cases v using FreeMonoid.mulCasesOn with
      | one => simp at hlen
      | of_mul b v =>
        simp only [toList_of_mul, List.length_cons, Nat.succ.injEq] at hlen
        simpa only [map_mul, lift_eval_of, f, mul_inv_rev, inv_inv, mul_assoc] using
          C.mul_mem (hd a) (C.mul_mem (hcon _ (ih v hlen)) (C.inv_mem (hd b)))
  apply lift_injective_of_disjoint f
  intro u v he
  -- Append the other side of the relation to each tail. The appended factors cancel.
  have hm := hcoset (u * (of true * v)) (v * (of false * u)) (by
    simp only [toList_mul, toList_of, List.length_append, List.length_singleton]
    omega)
  simp only [map_mul, lift_eval_of, ← he, mul_inv_rev, mul_assoc, mul_inv_cancel_left] at hm
  have hu : lift f u = g * x * g⁻¹ * lift f v := by
    simpa [f, d, mul_assoc] using congrArg (g * ·) he
  exact hout (by simpa [hu, mul_assoc] using hm)

variable [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- In a group with a linear order invariant under both left and right multiplication,
let $C$ be a nonnormal subgroup containing the interval between any two of its elements.
Then two elements greater than $1$ freely generate a monoid: evaluation on the two letters
is injective on all finite words, including the empty word, which evaluates to $1$.

Source: [J. Sánchez, *Free group algebras in Malcev–Neumann skew fields of fractions*
(arXiv:1107.2429v1, §3.3, Lemma 13 and the end of its proof,
pp. 12–13) (not read; unverified)][sanchez2014free]. -/
public theorem exists_positive_freeMonoid_of_not_normal (C : Subgroup G)
    (hC : Set.OrdConnected (C : Set G)) (hn : ¬ C.Normal) :
    ∃ f : Bool → G, (∀ b, 1 < f b) ∧ Function.Injective (FreeMonoid.lift f) := by
  have side (z : G) (hz : z ∉ C) : (∀ a ∈ C, z < a) ∨ (∀ a ∈ C, a < z) := by
    rcases le_total z 1 with h | h
    · exact Or.inl fun a ha ↦ lt_of_not_ge fun he ↦ hz (hC.out ha C.one_mem ⟨he, h⟩)
    · exact Or.inr fun a ha ↦ lt_of_not_ge fun he ↦ hz (hC.out C.one_mem ha ⟨h, he⟩)
  have hfail : ¬ ∀ x ∈ C, ∀ g : G, g * x * g⁻¹ ∈ C := fun h ↦ hn ⟨h⟩
  push Not at hfail
  obtain ⟨y, hy, g, hg⟩ := hfail
  have hgC : g ∉ C := fun h ↦ hg (C.mul_mem (C.mul_mem h hy) (C.inv_mem h))
  -- Replace the witness by its inverse if necessary so its conjugate bounds C above.
  obtain ⟨x, hx, hbound⟩ : ∃ x ∈ C, ∀ a ∈ C, a < g * x * g⁻¹ := by
    rcases side _ hg with h | h
    · refine ⟨y⁻¹, C.inv_mem hy, fun a ha ↦ ?_⟩
      simpa [mul_assoc] using inv_lt_inv_iff.mpr (h _ (C.inv_mem ha))
    · exact ⟨y, hy, h⟩
  have hupper (a : G) (ha : a ∈ C) : g⁻¹ * a * g ≤ x := by
    simpa [mul_assoc] using mul_le_mul_left (mul_le_mul_right (hbound a ha).le g⁻¹) g
  have hcon (a : G) (ha : a ∈ C) : g⁻¹ * a * g ∈ C := by
    refine hC.out (C.inv_mem hx) hx ⟨?_, hupper a ha⟩
    simpa [mul_assoc] using inv_le_inv_iff.mpr (hupper _ (C.inv_mem ha))
  let f : Bool → G := fun b ↦ (if b then x else 1) * g⁻¹
  have hf : Function.Injective (lift f) :=
    lift_injective_of_contraction C hx (fun h ↦ (hbound _ h).false) hcon
  have hd (b : Bool) : (if b then x else 1) ∈ C := by cases b <;> simp [hx]
  rcases side _ hgC with h | h
  · exact ⟨f, fun b ↦ lt_mul_inv_iff_lt.mpr (h _ (hd b)), hf⟩
  -- Both generators are negative in this case. Invert them and reverse the words.
  refine ⟨fun b ↦ (f b)⁻¹, fun b ↦ one_lt_inv'.mpr (mul_inv_lt_one_iff.mpr (h _ (hd b))), ?_⟩
  intro u v huv
  have he : lift f (ofList u.toList.reverse) = lift f (ofList v.toList.reverse) := by
    simpa [lift_apply, List.map_reverse, List.prod_reverse_noncomm, Function.comp_def] using huv
  simpa [FreeMonoid.ext_iff] using hf he

end Subgroup
