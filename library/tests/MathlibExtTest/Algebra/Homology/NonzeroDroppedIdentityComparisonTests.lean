/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductArrowMonoEpiCriteria
public import MathlibExt.CategoryTheory.Limits.ProductProjectionExactComparisonCriterion
public import MathlibExtTest.Algebra.Homology.NonfaithfulProjectionZeroComponentTests
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Nonzero dropped identity maps satisfy the sharper original comparison criterion

For the original pair Z=(ℤ,ℤ), the dropped object is not zero and first
projection is not locally injective on incoming/outgoing maps. Nevertheless the
original identity arrow has mono and epi dropped component; both product and
projected coefficient maps are isomorphisms. This actual example shows why the
sharp dropped-map criterion is weaker than zero-object/local-Hom reflection.
No expected comparison model or category factory is supplied.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonzeroDroppedIdentityComparison

open MathlibExtTest.NonfaithfulProjectionZeroComponent

/-- **The original dropped integral object is nonzero.**
For Z=(ℤ,ℤ), IsZero Z.2 would identify id_ℤ with zero. Evaluating that
actual identity at1 contradicts1≠0, so the original dropped object is nonzero
without an expected local-faithfulness or comparison premise.

Source: derived here.
-/
theorem dropped_integral_not_isZero : ¬ IsZero Z.2 := by
  intro h
  have hid := (IsZero.iff_id_eq_zero _).mp h
  have h1 := congrArg (fun f : Z.2 ⟶ Z.2 => f 1) hid
  exact (by decide : (1 : ℤ) ≠ 0) h1

/-- **The actual original dropped identity component is monic.**
For the original identity product arrow id_Z, its second component is exactly
id_ℤ and native monicity holds. This is an actual arrow property even though
the original dropped object is nonzero; no zero-component or expected comparison
outcome is assumed.

Source: derived here.
-/
theorem dropped_identity_mono : Mono ((𝟙 Z : Z ⟶ Z).2) := inferInstance

/-- **The actual original dropped identity component is epic.**
For id_Z, second component id_ℤ is native epi. The original dropped map
therefore meets the sharp epi criterion while its object is nonzero, retaining
actual original module maps without an assumed local faithful projection.

Source: derived here.
-/
theorem dropped_identity_epi : Epi ((𝟙 Z : Z ⟶ Z).2) := inferInstance

/-- **The actual original product identity is monic by the sharp component criterion.**
Both original components of id_Z are native monos, so the product-arrow
criterion gives Mono id_Z. This concretely uses actual dropped-map monicity,
not zero-object/local-Hom injectivity of first projection or an expected kernel model.

Source: derived here.
-/
theorem product_identity_mono : Mono (𝟙 Z : Z ⟶ Z) :=
  mono_product_arrow_of_components (𝟙 Z)

/-- **The actual original product identity is epic by the sharp component criterion.**
Both original identity components are native epis, giving Epi id_Z by the
exact product-arrow result. Original dropped objects remain nonzero, so no
zero-component or target projection-faithfulness premise is needed.

Source: derived here.
-/
theorem product_identity_epi : Epi (𝟙 Z : Z ⟶ Z) :=
  epi_product_arrow_of_components (𝟙 Z)

/-- **The original projection remains noninjective on incoming Hom maps at Z.**
Actual a=(0,id_ℤ) and b=(0,0) have equal first projections but are unequal.
Thus the stronger local-Hom recovery hypothesis fails at the same original
object where dropped identity mono/epi conditions hold, without expected model assumptions.

Source: derived here.
-/
theorem projection_not_locally_injective_into_Z :
    ¬ (∀ {X : ModuleCat.{0} ℤ × ModuleCat.{0} ℤ} (f g : X ⟶ Z),
      (CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map f =
        (CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map g → f = g) :=
  fun h => original_witnesses_ne (h a b projected_witnesses_equal)

/-- **Actual dropped-map mono/epi hold despite nonzero object and failed local recovery.**
For original id_Z, the dropped map is mono and epi while Z.2 is not
zero and first-projection incoming Hom recovery fails. This is the literal
counterexample separating the sharp original-arrow comparison condition from the
stronger objectwise local-faithfulness hypothesis.

Source: derived here.
-/
theorem nonzero_dropped_map_sharper_than_local_zero :
    Mono ((𝟙 Z : Z ⟶ Z).2) ∧ Epi ((𝟙 Z : Z ⟶ Z).2) ∧
      ¬ IsZero Z.2 ∧
      ¬ (∀ {X : ModuleCat.{0} ℤ × ModuleCat.{0} ℤ} (f g : X ⟶ Z),
        (CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map f =
          (CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map g → f = g) :=
  ⟨dropped_identity_mono,dropped_identity_epi,dropped_integral_not_isZero,
    projection_not_locally_injective_into_Z⟩

/-- **The actual original integral identity has invertible projected kernel comparison.**
For coefficient F=(id,id) on ModuleCat ℤ and original f=id_ℤ, the
first projection yields id_ℤ. Its native original-mono comparison criterion
gives IsIso κ, while the actual dropped coefficient map is id_ℤ on a
nonzero object. No local faithful projection or expected comparison is assumed.

Source: derived here.
-/
theorem projected_identity_kernelComparison_isIso
    [(Functor.prod' (𝟭 (ModuleCat.{0} ℤ)) (𝟭 (ModuleCat.{0} ℤ))).PreservesZeroMorphisms]
    [(CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).PreservesZeroMorphisms] :
    IsIso (kernelComparison (𝟙 (ModuleCat.of ℤ ℤ))
      (Functor.prod' (𝟭 (ModuleCat.{0} ℤ)) (𝟭 (ModuleCat.{0} ℤ)) ⋙
        CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ))) := by
  apply (isIso_kernelComparison_iff_mono_map _ _).mpr
  infer_instance

/-- **The actual original integral identity has invertible projected cokernel comparison.**
For the same coefficient pairing and original identity epi, first projection
retains id_ℤ, so the native original-epi criterion gives comparison Iso. The
dropped identity acts on a nonzero integral module; no objectwise local-zero
or global faithful projection premise is needed.

Source: derived here.
-/
theorem projected_identity_cokernelComparison_isIso
    [(Functor.prod' (𝟭 (ModuleCat.{0} ℤ)) (𝟭 (ModuleCat.{0} ℤ))).PreservesZeroMorphisms]
    [(CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).PreservesZeroMorphisms] :
    IsIso (cokernelComparison (𝟙 (ModuleCat.of ℤ ℤ))
      (Functor.prod' (𝟭 (ModuleCat.{0} ℤ)) (𝟭 (ModuleCat.{0} ℤ)) ⋙
        CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ))) := by
  apply (isIso_cokernelComparison_iff_epi_map _ _).mpr
  infer_instance

end MathlibExtTest.NonzeroDroppedIdentityComparison
