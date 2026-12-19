/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCriteria
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The residual quotient as the composition-comparison cokernel

For filtration-compatible f and g, the residual projection from O(g∘f)
annihilates the comparison from O(f). Exactness and surjectivity make this
projection a cokernel. The canonical chosen cokernel is identified with the
residual quotient, including the projection and unique factorization laws.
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

/-- The residual projection is a colimiting cokernel cofork for the
composition comparison. Its exactness and epimorphism are derived from
filtration compatibility, with no chosen isomorphism as input.
-/
def compositionResidualIsCokernel :
    IsColimit (CokernelCofork.ofπ
      (ModuleCat.ofHom (f.compositionResidualProjection g F G H))
      (f.compositionRightComplex g F G H hG).zero) := by
  letI : Epi (f.compositionRightComplex g F G H hG).g :=
    f.compositionRightComplex_epi_g g F G H hG
  exact (f.compositionRightComplex_exact g F G H hF hG).gIsCokernel

/-- The chosen cokernel of O(f) → O(g∘f) is canonically isomorphic to the
residual T/(S + F + ker(g∘f)), where S = f⁻¹(G) and T = (g∘f)⁻¹(H).
The isomorphism comes from uniqueness of the two cokernel cocones.
-/
def compositionResidualCokernelIso :
    cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) ≅
      ModuleCat.of R (f.CompositionResidual g F G H) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (f.compositionResidualIsCokernel g F G H hF hG)

/-- The cokernel isomorphism carries the chosen cokernel projection to the
represented residual projection.
-/
@[reassoc]
theorem compositionResidualCokernelIso_π :
    cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) ≫
        (f.compositionResidualCokernelIso g F G H hF hG).hom =
      ModuleCat.ofHom (f.compositionResidualProjection g F G H) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (f.compositionResidualIsCokernel g F G H hF hG) WalkingParallelPair.one

/-- The inverse isomorphism carries the residual projection back to the
chosen cokernel projection.
-/
@[reassoc]
theorem compositionResidualCokernelIso_π_inv :
    ModuleCat.ofHom (f.compositionResidualProjection g F G H) ≫
        (f.compositionResidualCokernelIso g F G H hF hG).inv =
      cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) := by
  apply (cancel_mono (f.compositionResidualCokernelIso g F G H hF hG).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    compositionResidualCokernelIso_π]

/-- A map from O(g∘f) that annihilates the comparison from O(f) factors
uniquely through the residual quotient. This is the full universal property
for arbitrary targets in ModuleCat.
-/
theorem compositionResidual_factor_existsUnique {A : ModuleCat.{uM} R}
    (k : ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ⟶ A)
    (hk : ModuleCat.ofHom (f.compositionObstructionMap g F G H hG) ≫ k = 0) :
    ∃! d : ModuleCat.of R (f.CompositionResidual g F G H) ⟶ A,
      ModuleCat.ofHom (f.compositionResidualProjection g F G H) ≫ d = k := by
  let S := f.compositionRightComplex g F G H hG
  let hS : S.Exact := f.compositionRightComplex_exact g F G H hF hG
  letI : Epi S.g := f.compositionRightComplex_epi_g g F G H hG
  refine ⟨hS.desc k hk, hS.g_desc k hk, ?_⟩
  intro d hd
  exact (cancel_epi S.g).mp (hd.trans (hS.g_desc k hk).symm)

/-- The colimiting residual cofork gives the same descent as the chosen
cokernel after transport along its canonical isomorphism.
-/
theorem compositionResidualCokernelIso_hom_desc {A : ModuleCat.{uM} R}
    (k : ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ⟶ A)
    (hk : ModuleCat.ofHom (f.compositionObstructionMap g F G H hG) ≫ k = 0) :
    (f.compositionResidualCokernelIso g F G H hF hG).hom ≫
        (f.compositionResidualIsCokernel g F G H hF hG).desc
          (CokernelCofork.ofπ k hk) =
      cokernel.desc (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) k hk := by
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))).mp
  rw [← Category.assoc, compositionResidualCokernelIso_π]
  exact (Cofork.IsColimit.π_desc _).trans (cokernel.π_desc _ _ _).symm

end LinearMap
