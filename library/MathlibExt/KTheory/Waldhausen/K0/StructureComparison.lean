/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.KTheory.Waldhausen.K0.WaldhausenExactFunctor

/-! # Comparing Waldhausen structures on one category -/

public noncomputable section

open CategoryTheory Limits

universe u v

namespace WaldhausenKTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C]
  {W V U : WaldhausenCategoryWithoutGluing C}

/-- Increasing either morphism property adds relations to the same free abelian
 group. The witness pushout of a cofiber sequence is unchanged. -/
lemma K0Rel_le_of_structure_le (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences) : @K0Rel C _ _ W ≤ @K0Rel C _ _ V := by
  unfold K0Rel
  rw [AddSubgroup.closure_le]
  intro a ha
  apply AddSubgroup.subset_closure
  rcases ha with h | h
  · obtain ⟨X, Y, f, hf, rfl⟩ := h
    exact Or.inl ⟨X, Y, f, hWeak _ hf, rfl⟩
  · obtain ⟨X, Y, Z, f, g, ⟨hf, hPush⟩, rfl⟩ := h
    exact Or.inr ⟨X, Y, Z, f, g, ⟨hCof _ hf, hPush⟩, rfl⟩

/-- The identity functor is exact from a structure to one with more cofibrations
and weak equivalences. It sends each chosen pushout to that very pushout. -/
lemma identity_exact_of_structure_le (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences) :
    @Functor.IsWaldhausenExact C _ _ W C _ _ V (Functor.id C) := by
  refine @Functor.IsWaldhausenExact.mk C _ _ W C _ _ V (Functor.id C) ?_ ?_ ?_ ?_
  · intro X h
    exact h
  · intro X Y f h
    exact hCof f h
  · intro X Y f h
    exact hWeak f h
  · intro X Y X' P i f inl inr hi h
    exact h

/-- The native exact-functor map for an enlargement of Waldhausen structures. -/
abbrev K0.compareStructures (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences) : @K0 C _ _ W →+ @K0 C _ _ V :=
  @K0.mapOfWaldhausenExact C _ _ W C _ _ V (Functor.id C)
    (identity_exact_of_structure_le hCof hWeak)

/-- When the cofibrations and weak equivalences of `W` are included in those of `V`,
`K0.compareStructures` sends the class of `X` in `K0` for `W` to the class of the
same object `X` in `K0` for `V`. -/
@[simp]
lemma K0.compareStructures_mk (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences) (X : C) :
    K0.compareStructures hCof hWeak (@K0.mk C _ _ W X) = @K0.mk C _ _ V X :=
  @K0.mapOfWaldhausenExact_mk C _ _ W C _ _ V (Functor.id C)
    (identity_exact_of_structure_le hCof hWeak) X

/-- On the shared free abelian presentation, the native comparison is induced by
 the identity, rather than by a change of object representatives. -/
lemma K0.compareStructures_eq_quotientMap (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences) :
    K0.compareStructures hCof hWeak = QuotientAddGroup.map (@K0Rel C _ _ W)
      (@K0Rel C _ _ V) (AddMonoidHom.id _)
        (by rw [AddSubgroup.comap_id]; exact K0Rel_le_of_structure_le hCof hWeak) := by
  apply @K0.hom_ext C _ _ W
  intro X
  rw [K0.compareStructures_mk (W := W) (V := V) hCof hWeak X]
  simp only [K0.mk, QuotientAddGroup.map_mk, AddMonoidHom.id_apply]

/-- The comparison is onto: the same free abelian group presents both groups. -/
lemma K0.compareStructures_surjective (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences) :
    Function.Surjective (K0.compareStructures hCof hWeak) := by
  rw [K0.compareStructures_eq_quotientMap]
  rintro ⟨a⟩
  exact ⟨QuotientAddGroup.mk a, QuotientAddGroup.map_mk _ _ _ _ _⟩

/-- The kernel is the image of the enlarged relation subgroup in the original
Waldhausen group. -/
lemma K0.compareStructures_ker (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences) :
    (K0.compareStructures hCof hWeak).ker =
      (@K0Rel C _ _ V).map (QuotientAddGroup.mk' (@K0Rel C _ _ W)) := by
  rw [K0.compareStructures_eq_quotientMap]
  ext x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (@K0Rel C _ _ W) x
  have hzero (b : FreeAbelianGroup (Skeleton C)) :
      (QuotientAddGroup.mk b : @K0 C _ _ V) = 0 ↔ b ∈ @K0Rel C _ _ V := by
    rw [← map_zero (QuotientAddGroup.mk' (@K0Rel C _ _ V))]
    simpa only [QuotientAddGroup.mk'_apply, sub_zero] using
      (QuotientAddGroup.eq_iff_sub_mem (N := @K0Rel C _ _ V)
        (x := b) (y := 0))
  rw [AddMonoidHom.mem_ker, QuotientAddGroup.map_mk', AddMonoidHom.id_apply, hzero]
  constructor
  · intro h
    exact AddSubgroup.mem_map.mpr ⟨a, h, rfl⟩
  · rintro ⟨b, hb, hab⟩
    have hd : b - a ∈ @K0Rel C _ _ W := QuotientAddGroup.eq_iff_sub_mem.mp hab
    have h' := (@K0Rel C _ _ V).sub_mem hb (K0Rel_le_of_structure_le hCof hWeak hd)
    simpa only [sub_sub_cancel] using h'

/-- Successive enlargements give the comparison for the composite inclusions. -/
lemma K0.compareStructures_comp (hCof : W.cofibrations ≤ V.cofibrations)
    (hWeak : W.weakEquivalences ≤ V.weakEquivalences)
    (kCof : V.cofibrations ≤ U.cofibrations) (kWeak : V.weakEquivalences ≤ U.weakEquivalences) :
    (K0.compareStructures kCof kWeak).comp (K0.compareStructures hCof hWeak) =
      K0.compareStructures (hCof.trans kCof) (hWeak.trans kWeak) := by
  apply @K0.hom_ext C _ _ W
  intro X
  simp only [AddMonoidHom.comp_apply, K0.compareStructures_mk]

end WaldhausenKTheory
