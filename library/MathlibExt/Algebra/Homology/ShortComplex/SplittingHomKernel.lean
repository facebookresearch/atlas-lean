/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomLifts

/-!
# Kernel lifts and ambiguity of morphism to the third objects

A morphism to the middle object killed by g has the first-map lift x⋆r. Differences of morphisms
with the same
endpoint have unique first-map lifts; every morphism decomposes into its first and last
coordinates.

Let C be preadditive and let S₁ → S₂ → S₃ be a short complex with splitting s.
Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. Composition x⋆y means y∘x.

-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

include s in
/-- Last-map Hom vanishing is exactly membership in the first-map Hom image.

\(x\star g=0\Longleftrightarrow\exists a,\ a\star f=x\).

Source: derived here. -/
theorem comp_g_eq_zero_iff_exists_comp_f (x : P ⟶ S.X₂) :
    x ≫ S.g = 0 ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x := by
  constructor
  · intro hx
    exact ⟨x ≫ s.r, comp_retraction_comp_f s P x hx⟩
  · rintro ⟨a, rfl⟩
    rw [Category.assoc, S.zero, Limits.comp_zero]

include s in
/-- Every morphism to the third object is hit by the last-map Hom map.

\((x\mapsto x\star g)\text{ is surjective}\).

Source: derived here. -/
theorem comp_g_surjective :
    Function.Surjective (fun x : P ⟶ S.X₂ => x ≫ S.g) := by
  intro x
  exact ⟨x ≫ s.s, comp_section_comp_g s P x⟩

include s in
/-- Two middle lifts of the same endpoint differ by exactly a first-map image.

\(x\star g=y\star g\Longleftrightarrow\exists a,\ a\star f=x-y\).

Source: derived here. -/
theorem comp_g_eq_iff_exists_comp_f_sub (x y : P ⟶ S.X₂) :
    x ≫ S.g = y ≫ S.g ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x - y := by
  rw [← sub_eq_zero, ← Preadditive.sub_comp]
  exact comp_g_eq_zero_iff_exists_comp_f s P (x - y)

include s in
/-- The difference coefficient of two endpoint lifts is unique.

\(a\star f=x-y=b\star f\Longrightarrow a=b\).

Source: derived here. -/
theorem comp_f_sub_lift_unique
    (x y : P ⟶ S.X₂) (a b : P ⟶ S.X₁)
    (ha : a ≫ S.f = x - y) (hb : b ≫ S.f = x - y) : a = b := by
  letI : Mono S.f := s.mono_f
  exact (cancel_mono S.f).1 (ha.trans hb.symm)

/-- The section gives a canonical representative of every endpoint Hom fiber.

\(x=(x\star r)\star f+(x\star g)\star\sigma\).

Source: derived here. -/
theorem hom_decomposition (x : P ⟶ S.X₂) :
    x = (x ≫ s.r) ≫ S.f + (x ≫ S.g) ≫ s.s := by
  have h := congrArg (fun z : S.X₂ ⟶ S.X₂ => x ≫ z) s.id
  rw [Preadditive.comp_add, Category.comp_id] at h
  simpa only [Category.assoc] using h.symm



end CategoryTheory.ShortComplex.Splitting
