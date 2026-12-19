/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernel
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# The range-quotient presentation of the composition residual

The cokernel in ModuleCat has its standard quotient-by-range chart. Its
comparison with the residual cokernel gives the quotient O(g∘f)/range(c),
where c : O(f) → O(g∘f), as another presentation of the same residual.
Projection, representative and equality laws keep both presentations coherent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)

/-- The standard quotient by the comparison range is canonically
isomorphic to the residual quotient. Both charts come from the same
chosen cokernel; no new quotient or expected isomorphism is an input.
-/
def compositionRangeQuotientIso :
    ModuleCat.of R (((g.comp f).StrictnessObstruction F H) ⧸
      (f.compositionObstructionMap g F G H hG).range) ≅
        ModuleCat.of R (f.CompositionResidual g F G H) :=
  (ModuleCat.cokernelIsoRangeQuotient
    (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))).symm ≪≫
      f.compositionResidualCokernelIso g F G H hF hG

/-- The quotient-by-range projection is read by the residual projection
under the canonical chart.
-/
@[reassoc]
theorem compositionRangeQuotientIso_projection :
    ModuleCat.ofHom (f.compositionObstructionMap g F G H hG).range.mkQ ≫
        (f.compositionRangeQuotientIso g F G H hF hG).hom =
      ModuleCat.ofHom (f.compositionResidualProjection g F G H) := by
  rw [compositionRangeQuotientIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv, compositionResidualCokernelIso_π]

/-- The chart sends the comparison-range class of an obstruction element
x to its residual image.
-/
theorem compositionRangeQuotientIso_apply_mk
    (x : (g.comp f).StrictnessObstruction F H) :
    (f.compositionRangeQuotientIso g F G H hF hG).hom.hom (Submodule.Quotient.mk x) =
      f.compositionResidualProjection g F G H x := by
  have h := congrArg
    (fun k : ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ⟶
      ModuleCat.of R (f.CompositionResidual g F G H) => k.hom x)
    (f.compositionRangeQuotientIso_projection g F G H hF hG)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mkQ_apply] using h

/-- The inverse chart recovers the quotient-by-range class from any
residual image.
-/
theorem compositionRangeQuotientIso_inv_apply_projection
    (x : (g.comp f).StrictnessObstruction F H) :
    (f.compositionRangeQuotientIso g F G H hF hG).inv.hom
        (f.compositionResidualProjection g F G H x) = Submodule.Quotient.mk x := by
  rw [← f.compositionRangeQuotientIso_apply_mk g F G H hF hG x]
  have h := congrArg
    (fun k : ModuleCat.of R (((g.comp f).StrictnessObstruction F H) ⧸
        (f.compositionObstructionMap g F G H hG).range) ⟶
      ModuleCat.of R (((g.comp f).StrictnessObstruction F H) ⧸
        (f.compositionObstructionMap g F G H hG).range) =>
      k.hom (Submodule.Quotient.mk x))
    (f.compositionRangeQuotientIso g F G H hF hG).hom_inv_id
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

/-- Two obstruction elements have the same residual image exactly when
their difference lies in the range of the composition comparison.
-/
theorem compositionResidualProjection_eq_iff_range
    (x y : (g.comp f).StrictnessObstruction F H) :
    f.compositionResidualProjection g F G H x = f.compositionResidualProjection g F G H y ↔
      x - y ∈ (f.compositionObstructionMap g F G H hG).range := by
  have hi : Function.Injective (f.compositionRangeQuotientIso g F G H hF hG).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    apply (Submodule.Quotient.eq (f.compositionObstructionMap g F G H hG).range).mp
    apply hi
    simpa only [compositionRangeQuotientIso_apply_mk] using h
  · intro h
    have he := congrArg (f.compositionRangeQuotientIso g F G H hF hG).hom.hom
      ((Submodule.Quotient.eq (f.compositionObstructionMap g F G H hG).range).mpr h)
    simpa only [compositionRangeQuotientIso_apply_mk] using he

/-- Every residual class is represented in the quotient by the comparison
range, through the standard projection.
-/
theorem compositionRangeQuotientIso_exists_representative
    (z : f.CompositionResidual g F G H) :
    ∃ x : (g.comp f).StrictnessObstruction F H,
      (f.compositionRangeQuotientIso g F G H hF hG).hom.hom (Submodule.Quotient.mk x) = z := by
  obtain ⟨x, hx⟩ := f.compositionResidualProjection_surjective g F G H z
  exact ⟨x, (f.compositionRangeQuotientIso_apply_mk g F G H hF hG x).trans hx⟩

end LinearMap
