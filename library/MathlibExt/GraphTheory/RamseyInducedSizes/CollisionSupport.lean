/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PetalFirstBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Distinct labels after deleting exceptional particles

The size of a label's support is bounded using the number of ordered collisions in the original
family. Deleting any prescribed set of particles only decreases that latter number.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The ordered off-diagonal pairs in `F` with equal labels. -/
@[expose] public def offCollisions {V α : Type*} [DecidableEq α]
    (F : Finset V) (f : V → α) : Finset (V × V) :=
  F.offDiag.filter fun p => f p.1 = f p.2

private theorem collision_energy {V α : Type*} [DecidableEq α] (F : Finset V)
    (f : V → α) : ∑ a ∈ F.image f, (F.filter fun x => f x = a).card ^ 2 =
      F.card + (offCollisions F f).card := by
  classical
  let E := (F ×ˢ F).filter fun p => f p.1 = f p.2
  have hmap : Set.MapsTo (fun p : V × V => f p.1) E (F.image f) := fun p hp =>
    mem_image.mpr ⟨p.1, (mem_product.mp (mem_filter.mp hp).1).1, rfl⟩
  have hrow (a : α) : E.filter (fun p => f p.1 = a) =
      (F.filter fun x => f x = a) ×ˢ (F.filter fun x => f x = a) := by
    ext ⟨u,v⟩
    simp only [E, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hu,hv⟩,he⟩,huv⟩
      exact ⟨⟨hu,huv⟩, hv, he ▸ huv⟩
    · rintro ⟨⟨hu,he⟩,hv,he'⟩
      exact ⟨⟨⟨hu,hv⟩,he.trans he'.symm⟩, he⟩
  have hc := card_eq_sum_card_fiberwise hmap
  simp only [hrow, card_product, ← sq] at hc
  rw [← hc]
  have hdiag : E.filter (fun p => p.1 = p.2) = F.image (fun u => (u,u)) := by
    ext ⟨u,v⟩
    simp only [E, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hu,_⟩,_⟩, rfl⟩
      exact ⟨u,hu,rfl,rfl⟩
    · rintro ⟨a,ha,rfl,rfl⟩
      exact ⟨⟨⟨ha,ha⟩,rfl⟩,rfl⟩
  have hoff : E.filter (fun p => ¬p.1 = p.2) = offCollisions F f := by
    ext p
    simp only [E, offCollisions, mem_offDiag, mem_product, mem_filter, ne_eq]
    tauto
  have h := card_filter_add_card_filter_not (s := E) (fun p => p.1 = p.2)
  rw [hdiag, hoff, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at h
  exact h.symm

/-- For any subfamily `T ⊆ F` and labels `f`, the count `T.card²` is at most the number of
labels on `T` times `F.card` plus the ordered off-diagonal collision count, in parentheses. -/
public theorem support_from_collisions {V α : Type*} [DecidableEq α]
    (f : V → α) {T F : Finset V} (hTF : T ⊆ F) :
    T.card ^ 2 ≤ (T.image f).card * (F.card + (offCollisions F f).card) := by
  let a t := (T.filter (fun v => f v = t)).card
  have hc : T.card = ∑ t ∈ T.image f, a t := card_eq_sum_card_fiberwise
    (show Set.MapsTo f T (T.image f) from fun u hu => mem_image.mpr ⟨u,hu,rfl⟩)
  have hsq := sum_mul_sq_le_sq_mul_sq (T.image f) (fun _ => (1 : ℕ)) a
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, ← hc] at hsq
  have he : (∑ t ∈ T.image f, a t ^ 2) = T.card + (offCollisions T f).card := collision_energy T f
  rw [he] at hsq
  apply hsq.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (card_le_card hTF) (card_le_card ?_)))
  exact filter_subset_filter _ (offDiag_mono hTF)

end MathlibExt.GraphTheory.RamseyInducedSizes
