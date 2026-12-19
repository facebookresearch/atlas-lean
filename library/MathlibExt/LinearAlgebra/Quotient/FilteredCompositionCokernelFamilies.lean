/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelMaps
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelDetection
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionFamilies

/-!
# Filtration diagrams of composition cokernels

The actual cokernels of the comparison maps form a diagram over an arbitrary
preorder. The native cokernel projections are natural, and the earned residual
isomorphisms assemble into an isomorphism of diagrams. When the first filtered
map is strict at each level, vanishing of this diagram is equivalent to
strictness of the composite at every level.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uP uI

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (mF : Monotone F) (mG : Monotone G) (mH : Monotone H)

/-- A refinement from a filtration level to itself is the identity square. -/
theorem compositionLevelSquare_identity (i : I) :
    f.compositionLevelSquare g F G H mF mG mH (le_refl i) =
      FilteredCompositionSquare.identity f g (F i) (G i) (H i) := by
  apply FilteredCompositionSquare.ext <;> rfl

/-- Successive filtration refinements compose as the original row squares. -/
theorem compositionLevelSquare_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    f.compositionLevelSquare g F G H mF mG mH (hij.trans hjk) =
      (f.compositionLevelSquare g F G H mF mG mH hij).comp
        (f.compositionLevelSquare g F G H mF mG mH hjk) := by
  apply FilteredCompositionSquare.ext <;> rfl

variable (hcomp : ∀ i, G i ≤ (H i).comap g)

/-- The chosen cokernels of the composition comparisons form a filtration diagram. -/
def compositionCokernelDiagram : I ⥤ ModuleCat.{uM} R where
  obj i := cokernel (ModuleCat.ofHom
    (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i)))
  map {i j} hij :=
    (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).cokernelMap
      (hcomp i) (hcomp j)
  map_id i := by
    change (f.compositionLevelSquare g F G H mF mG mH (le_refl i)).cokernelMap
      (hcomp i) (hcomp i) = 𝟙 _
    rw [compositionLevelSquare_identity]
    exact FilteredCompositionSquare.cokernelMap_identity (hcomp i)
  map_comp {i j k} hij hjk := by
    change (f.compositionLevelSquare g F G H mF mG mH
      ((leOfHom hij).trans (leOfHom hjk))).cokernelMap (hcomp i) (hcomp k) =
        (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).cokernelMap
          (hcomp i) (hcomp j) ≫
        (f.compositionLevelSquare g F G H mF mG mH (leOfHom hjk)).cokernelMap
          (hcomp j) (hcomp k)
    rw [compositionLevelSquare_comp]
    exact (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).cokernelMap_comp
      (f.compositionLevelSquare g F G H mF mG mH (leOfHom hjk))
      (hcomp i) (hcomp j) (hcomp k)

/-- The native cokernel projections form a morphism of filtration diagrams. -/
def compositionCokernelProjection :
    (g.comp f).strictnessObstructionDiagram F H mF mH ⟶
      f.compositionCokernelDiagram g F G H mF mG mH hcomp where
  app i := cokernel.π (ModuleCat.ofHom
    (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i)))
  naturality {i j} hij := by
    change ModuleCat.ofHom
        (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).compositeSquare.obstructionMap ≫
        cokernel.π (ModuleCat.ofHom
          (f.compositionObstructionMap g (F j) (G j) (H j) (hcomp j))) =
      cokernel.π (ModuleCat.ofHom
          (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i))) ≫
        (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).cokernelMap
          (hcomp i) (hcomp j)
    exact ((f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).cokernelMap_π
      (hcomp i) (hcomp j)).symm

/-- The canonical residual isomorphisms are natural across all filtration levels. -/
def compositionCokernelResidualNatIso (hsource : ∀ i, F i ≤ (G i).comap f) :
    f.compositionCokernelDiagram g F G H mF mG mH hcomp ≅
      f.compositionResidualDiagram g F G H mF mG mH :=
  NatIso.ofComponents
    (fun i => f.compositionResidualCokernelIso g (F i) (G i) (H i)
      (hsource i) (hcomp i)) (by
      intro i j hij
      change (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).cokernelMap
          (hcomp i) (hcomp j) ≫
          (f.compositionResidualCokernelIso g (F j) (G j) (H j)
            (hsource j) (hcomp j)).hom =
        (f.compositionResidualCokernelIso g (F i) (G i) (H i)
          (hsource i) (hcomp i)).hom ≫
          ModuleCat.ofHom
            (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).residualMap
      exact (f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)).
        residualCokernelIso_naturality (hsource i) (hsource j) (hcomp i) (hcomp j))

/-- The diagram isomorphism retains the existing residual projection at every level. -/
@[reassoc]
theorem compositionCokernelProjection_residualNatIso
    (hsource : ∀ i, F i ≤ (G i).comap f) :
    f.compositionCokernelProjection g F G H mF mG mH hcomp ≫
        (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource).hom =
      f.compositionResidualTransformation g F G H mF mG mH := by
  apply NatTrans.ext
  intro i
  change cokernel.π (ModuleCat.ofHom
      (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i))) ≫
      (f.compositionResidualCokernelIso g (F i) (G i) (H i)
        (hsource i) (hcomp i)).hom =
    ModuleCat.ofHom (f.compositionResidualProjection g (F i) (G i) (H i))
  exact f.compositionResidualCokernelIso_π g (F i) (G i) (H i) (hsource i) (hcomp i)

/-- With a strict first map, the cokernel diagram vanishes exactly for strict composites. -/
theorem compositionCokernelDiagram_isZero_iff
    (hsource : ∀ i, F i ≤ (G i).comap f)
    (hstrict : ∀ i, f.IsStrictAt (F i) (G i)) :
    IsZero (f.compositionCokernelDiagram g F G H mF mG mH hcomp) ↔
      ∀ i, (g.comp f).IsStrictAt (F i) (H i) := by
  rw [Functor.isZero_iff]
  constructor
  · intro h i
    exact (f.isStrictAt_comp_iff_isZero_compositionCokernel g
      (F i) (G i) (H i) (hsource i) (hcomp i) (hstrict i)).mpr (h i)
  · intro h i
    exact (f.isStrictAt_comp_iff_isZero_compositionCokernel g
      (F i) (G i) (H i) (hsource i) (hcomp i) (hstrict i)).mp (h i)

end LinearMap
