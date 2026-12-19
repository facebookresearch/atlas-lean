/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernel
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Transport of the residual cokernel by a target functor

A zero-preserving functor gives a canonical map from the cokernel of the
mapped composition comparison to the image of the residual quotient.
The map reads the image of the residual projection. Cokernel preservation,
rather than flatness or a supplied comparison isomorphism, makes it an iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP uD vD

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)
  (L : ModuleCat.{uM} R ⥤ D) [L.PreservesZeroMorphisms]
  [HasCokernel (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))]

/-- The target-functor comparison maps the cokernel of the mapped
composition comparison to the mapped residual quotient. It is defined
without a cokernel-preservation or isomorphism assumption.
-/
def compositionResidualComparison :
    cokernel (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ⟶
      L.obj (ModuleCat.of R (f.CompositionResidual g F G H)) :=
  cokernelComparison (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) L ≫
    L.map (f.compositionResidualCokernelIso g F G H hF hG).hom

/-- The target comparison takes the chosen target cokernel projection to
the image of the residual projection under L.
-/
@[reassoc]
theorem compositionResidualComparison_π :
    cokernel.π (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ≫
        f.compositionResidualComparison g F G H hF hG L =
      L.map (ModuleCat.ofHom (f.compositionResidualProjection g F G H)) := by
  rw [compositionResidualComparison, ← Category.assoc, π_comp_cokernelComparison,
    ← L.map_comp, compositionResidualCokernelIso_π]

/-- The target comparison is the unique map with its projection equation.
The claim uses only the universal property of the target cokernel.
-/
theorem compositionResidualComparison_unique
    (q : cokernel (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ⟶
      L.obj (ModuleCat.of R (f.CompositionResidual g F G H)))
    (hq : cokernel.π
        (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ≫ q =
      L.map (ModuleCat.ofHom (f.compositionResidualProjection g F G H))) :
    q = f.compositionResidualComparison g F G H hF hG L := by
  apply (cancel_epi
    (cokernel.π (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))))).mp
  exact hq.trans (f.compositionResidualComparison_π g F G H hF hG L).symm

/-- Mapping a residual factorization agrees with descent from the mapped
comparison cokernel, after the target comparison. This is a readout law
before any cokernel-preservation hypothesis.
-/
theorem compositionResidualComparison_desc {A : ModuleCat.{uM} R}
    (k : ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ⟶ A)
    (hk : ModuleCat.ofHom (f.compositionObstructionMap g F G H hG) ≫ k = 0) :
    f.compositionResidualComparison g F G H hF hG L ≫
        L.map ((f.compositionResidualIsCokernel g F G H hF hG).desc
          (CokernelCofork.ofπ k hk)) =
      cokernel.desc (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))
        (L.map k) (by rw [← L.map_comp, hk, L.map_zero]) := by
  rw [compositionResidualComparison, Category.assoc, ← L.map_comp,
    compositionResidualCokernelIso_hom_desc, cokernelComparison_map_desc]

section Preserves

variable [PreservesColimit
  (parallelPair (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) 0) L]

/-- Actual preservation of the comparison cokernel gives an isomorphism
from the mapped comparison cokernel to the mapped residual quotient.
-/
def compositionResidualComparisonIso :
    cokernel (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ≅
      L.obj (ModuleCat.of R (f.CompositionResidual g F G H)) :=
  (PreservesCokernel.iso L
    (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))).symm ≪≫
      L.mapIso (f.compositionResidualCokernelIso g F G H hF hG)

/-- The isomorphism has the same canonical comparison map as its forward
morphism; no separate choice of a map is made after preservation.
-/
theorem compositionResidualComparisonIso_hom :
    (f.compositionResidualComparisonIso g F G H hF hG L).hom =
      f.compositionResidualComparison g F G H hF hG L := by
  simp only [compositionResidualComparisonIso, Iso.trans_hom, Iso.symm_hom,
    PreservesCokernel.iso_inv, Functor.mapIso_hom, compositionResidualComparison]

/-- The preserved comparison reads the mapped residual projection.
-/
@[reassoc]
theorem compositionResidualComparisonIso_π :
    cokernel.π (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ≫
        (f.compositionResidualComparisonIso g F G H hF hG L).hom =
      L.map (ModuleCat.ofHom (f.compositionResidualProjection g F G H)) := by
  rw [compositionResidualComparisonIso_hom, compositionResidualComparison_π]

/-- The inverse preserved comparison carries the mapped residual
projection to the chosen target cokernel projection.
-/
@[reassoc]
theorem compositionResidualComparisonIso_π_inv :
    L.map (ModuleCat.ofHom (f.compositionResidualProjection g F G H)) ≫
        (f.compositionResidualComparisonIso g F G H hF hG L).inv =
      cokernel.π (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) := by
  apply (cancel_mono (f.compositionResidualComparisonIso g F G H hF hG L).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    compositionResidualComparisonIso_π]

end Preserves

end LinearMap
