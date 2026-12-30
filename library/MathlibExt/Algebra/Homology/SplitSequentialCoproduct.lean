/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Tactic

/-! The difference map of an actually split sequential coproduct has a computed left inverse. -/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (X : ℕ → C) [HasCoproduct X]

noncomputable def splitSequenceRetractionLegs
    (r : ∀ n : ℕ, X (n + 1) ⟶ X n) : ∀ n : ℕ, X n ⟶ ∐ X
  | 0 => 0
  | n + 1 => r n ≫ (splitSequenceRetractionLegs r n - Sigma.ι X n)

noncomputable def sequenceCoproductShift (f : ∀ n : ℕ, X n ⟶ X (n + 1)) :
    ∐ X ⟶ ∐ X :=
  Sigma.desc (fun n => f n ≫ Sigma.ι X (n + 1))

noncomputable def splitSequenceCoproductRetraction
    (r : ∀ n : ℕ, X (n + 1) ⟶ X n) : ∐ X ⟶ ∐ X :=
  Sigma.desc (splitSequenceRetractionLegs X r)

lemma sequenceDifference_retraction
    (f : ∀ n : ℕ, X n ⟶ X (n + 1))
    (r : ∀ n : ℕ, X (n + 1) ⟶ X n)
    (hr : ∀ n : ℕ, f n ≫ r n = 𝟙 (X n)) :
    (𝟙 (∐ X) - sequenceCoproductShift X f) ≫
      splitSequenceCoproductRetraction X r = 𝟙 (∐ X) := by
  apply Sigma.hom_ext
  intro n
  calc
    Sigma.ι X n ≫ ((𝟙 (∐ X) - sequenceCoproductShift X f) ≫
        splitSequenceCoproductRetraction X r) =
      splitSequenceRetractionLegs X r n - f n ≫ splitSequenceRetractionLegs X r (n + 1) := by
        rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id]
        simp only [sequenceCoproductShift, splitSequenceCoproductRetraction,
          Preadditive.sub_comp, Category.assoc, Sigma.ι_comp_desc]
    _ = splitSequenceRetractionLegs X r n -
        (splitSequenceRetractionLegs X r n - Sigma.ι X n) := by
      simp only [splitSequenceRetractionLegs, ← Category.assoc, hr n, Category.id_comp]
    _ = Sigma.ι X n ≫ 𝟙 (∐ X) := by
      simp only [sub_sub_cancel, Category.comp_id]

/-- Monicity follows from actual retraction data, not an AB4 monicity assumption. -/
lemma mono_sequenceDifference
    (f : ∀ n : ℕ, X n ⟶ X (n + 1))
    (r : ∀ n : ℕ, X (n + 1) ⟶ X n)
    (hr : ∀ n : ℕ, f n ≫ r n = 𝟙 (X n)) :
    Mono (𝟙 (∐ X) - sequenceCoproductShift X f) :=
  mono_of_mono_fac (sequenceDifference_retraction X f r hr)

end CategoryTheory
