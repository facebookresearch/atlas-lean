/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module
public import MathlibExt.CategoryTheory.Preadditive.KilledBy
public import MathlibExt.CategoryTheory.Abelian.AcyclicResolutionNormalizationSign

/-!
# Triangular normalization on objects killed by two

In a preadditive category, the triangular normalization scalar fixes
every morphism whose source or target is killed by two. The corresponding
normalization automorphism of an object killed by two is the identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Preadditive

namespace CategoryTheory.Preadditive
variable {C : Type u} [Category.{v} C] [Preadditive C]

/- Proof implementation note.
The proved triangular normalization acts trivially from an two-torsion object.
-/

/-- In a preadditive category `C`, if `2 • 𝟙 A=0`, every
map `f : A → B` is fixed by the integer normalization
scalar `σ_n=(-1)^(n(n+1)/2)` in each degree `n`. -/
theorem IsKilledBy.normalization_sign_hom_source {A B : C} (hA : IsKilledBy A 2)
    (f : A ⟶ B) (n : ℕ) :
    ProjectiveResolution.acyclicResolutionNormalizationSign n • f = f := by
  rw [ProjectiveResolution.acyclicResolutionNormalizationSign_closed]
  exact hA.neg_one_pow_zsmul_hom_source f _

/- Proof implementation note.
The proved triangular normalization acts trivially into an two-torsion object.
-/

/-- In a preadditive category `C`, if `2 • 𝟙 B=0`, every
map `f : A → B` is fixed by the normalization scalar
`σ_n=(-1)^(n(n+1)/2)` in every degree `n`. -/
theorem IsKilledBy.normalization_sign_hom_target {A B : C} (hB : IsKilledBy B 2)
    (f : A ⟶ B) (n : ℕ) :
    ProjectiveResolution.acyclicResolutionNormalizationSign n • f = f := by
  rw [ProjectiveResolution.acyclicResolutionNormalizationSign_closed]
  exact hB.neg_one_pow_zsmul_hom_target f _

/-- In a preadditive category `C`, an object `A` with
`2 • 𝟙 A=0` has identity normalization automorphism
`σ_n • 𝟙 A` in every degree `n`. -/
theorem IsKilledBy.normalization_iso_eq_refl {A : C} (hA : IsKilledBy A 2) (n : ℕ) :
    ProjectiveResolution.acyclicResolutionNormalizationIso A n = Iso.refl A := by
  apply Iso.ext
  exact hA.normalization_sign_hom_source (𝟙 A) n

end CategoryTheory.Preadditive
