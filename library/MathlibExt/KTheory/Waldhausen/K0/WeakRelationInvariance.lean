/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.KTheory.Waldhausen.K0.Basic

/-!
# Invariance of Waldhausen K₀ relations under weak-equivalence zigzags

For two Waldhausen structures without gluing on the same pointed category,
weak-equivalence enlargement does not change the relation subgroup if the
cofibrations agree and each new weak arrow can be replaced, on its endpoints,
by a zigzag of old weak arrows. The proof works in the free abelian group,
before passing to the quotient.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject

universe v u

namespace WaldhausenKTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C]

/-- The directed object relation witnessed by an actual weak equivalence. Its
`Relation.EqvGen` is the relation of finite weak-equivalence zigzags.

Source: introduced here from the weak-equivalence class of a Waldhausen category without gluing. -/
def WeakArrowEndpoints (S : WaldhausenCategoryWithoutGluing C) (X Y : C) : Prop :=
  ∃ f : X ⟶ Y, S.weakEquivalences f

private abbrev basisElement (X : C) : FreeAbelianGroup (Skeleton C) :=
  FreeAbelianGroup.of (toSkeleton X)

private lemma weakSub_mem (S : WaldhausenCategoryWithoutGluing C)
    {X Y : C} (f : X ⟶ Y) (hf : S.weakEquivalences f) :
    basisElement Y - basisElement X ∈ @K0Rel C _ _ S := by
  apply AddSubgroup.subset_closure
  apply Set.mem_union_left
  exact ⟨X, Y, f, hf, rfl⟩

private lemma cofiberSub_mem (S : WaldhausenCategoryWithoutGluing C)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : @IsCofibrationSequence C _ _ S X Y Z f g) :
    basisElement Y - basisElement X - basisElement Z ∈ @K0Rel C _ _ S := by
  apply AddSubgroup.subset_closure
  apply Set.mem_union_right
  exact ⟨X, Y, Z, f, g, h, rfl⟩

private lemma cofiber_transfer (S T : WaldhausenCategoryWithoutGluing C)
    (hcof : S.cofibrations ≤ T.cofibrations)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : @IsCofibrationSequence C _ _ S X Y Z f g) :
    @IsCofibrationSequence C _ _ T X Y Z f g := by
  obtain ⟨hf, a, q, hpush⟩ := h
  exact ⟨hcof f hf, a, q, hpush⟩

private lemma weakZigzagSub_mem (S : WaldhausenCategoryWithoutGluing C)
    {X Y : C} (h : Relation.EqvGen (WeakArrowEndpoints S) X Y) :
    basisElement Y - basisElement X ∈ @K0Rel C _ _ S := by
  induction h with
  | rel _ _ h =>
      obtain ⟨f, hf⟩ := h
      exact weakSub_mem S f hf
  | refl _ =>
      rw [sub_self]
      exact AddSubgroup.zero_mem _
  | symm _ _ _ ih =>
      simpa only [neg_sub] using AddSubgroup.neg_mem (@K0Rel C _ _ S) ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
      simpa only [sub_add_sub_cancel] using AddSubgroup.add_mem (@K0Rel C _ _ S) ih₂ ih₁

/-- Enlarging weak equivalences without changing cofibrations leaves the actual
native `K0Rel` subgroup unchanged when all enlarged weak arrows have endpoints
connected by zigzags of original weak arrows.

Source: derived here from `WaldhausenKTheory.K0Rel` by adding endpoint differences along the
zigzag. -/
theorem K0Rel_eq_of_weakEquivalence_zigzags
    (W V : WaldhausenCategoryWithoutGluing C)
    (hcof : W.cofibrations = V.cofibrations)
    (hweak : W.weakEquivalences ≤ V.weakEquivalences)
    (hzigzag : ∀ {X Y : C} (f : X ⟶ Y), V.weakEquivalences f →
      Relation.EqvGen (WeakArrowEndpoints W) X Y) :
    @K0Rel C _ _ W = @K0Rel C _ _ V := by
  apply le_antisymm
  · rw [K0Rel, AddSubgroup.closure_le]
    rintro x hx
    rcases hx with hx | hx
    · obtain ⟨X, Y, f, hf, rfl⟩ := hx
      exact weakSub_mem V f (hweak f hf)
    · obtain ⟨X, Y, Z, f, g, h, rfl⟩ := hx
      exact cofiberSub_mem V f g (cofiber_transfer W V hcof.le f g h)
  · rw [K0Rel, AddSubgroup.closure_le]
    rintro x hx
    rcases hx with hx | hx
    · obtain ⟨X, Y, f, hf, rfl⟩ := hx
      exact weakZigzagSub_mem W (hzigzag f hf)
    · obtain ⟨X, Y, Z, f, g, h, rfl⟩ := hx
      exact cofiberSub_mem W f g (cofiber_transfer V W hcof.ge f g h)

end WaldhausenKTheory
