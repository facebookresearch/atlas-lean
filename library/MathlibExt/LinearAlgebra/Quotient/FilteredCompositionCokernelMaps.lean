/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernel
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionNaturality

/-!
# Commuting squares on composition cokernels

A commuting square of two filtered maps induces a map on the actual cokernel
of the composition-obstruction comparison. Its projection formula determines
the map, and the canonical residual isomorphism identifies it with the existing
residual quotient map. These maps respect identities and composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uP

namespace LinearMap.FilteredCompositionSquare

variable {R : Type uR} [Ring R]
  {M M' M'' : Type uM} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R M'] [Module R M'']
  {N N' N'' : Type uN} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [Module R N] [Module R N'] [Module R N'']
  {P P' P'' : Type uP} [AddCommGroup P] [AddCommGroup P'] [AddCommGroup P'']
  [Module R P] [Module R P'] [Module R P'']
  {f : M →ₗ[R] N} {g : N →ₗ[R] P}
  {F : Submodule R M} {G : Submodule R N} {H : Submodule R P}
  {f' : M' →ₗ[R] N'} {g' : N' →ₗ[R] P'}
  {F' : Submodule R M'} {G' : Submodule R N'} {H' : Submodule R P'}
  {f'' : M'' →ₗ[R] N''} {g'' : N'' →ₗ[R] P''}
  {F'' : Submodule R M''} {G'' : Submodule R N''} {H'' : Submodule R P''}
  (S : FilteredCompositionSquare f g F G H f' g' F' G' H')

/-- A filtered composition square acts on the actual comparison cokernels. -/
def cokernelMap (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') :
    cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) ⟶
      cokernel (ModuleCat.ofHom (f'.compositionObstructionMap g' F' G' H' hG')) :=
  cokernel.map _ _ (ModuleCat.ofHom S.firstSquare.obstructionMap)
    (ModuleCat.ofHom S.compositeSquare.obstructionMap) (by
      apply ModuleCat.hom_ext
      exact S.obstructionMap_comparison hG hG')

/-- The induced map has the prescribed composite-obstruction projection. -/
@[reassoc (attr := simp)]
theorem cokernelMap_π (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') :
    cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) ≫
        S.cokernelMap hG hG' =
      ModuleCat.ofHom S.compositeSquare.obstructionMap ≫
        cokernel.π (ModuleCat.ofHom (f'.compositionObstructionMap g' F' G' H' hG')) := by
  simp only [cokernelMap, cokernel.map, cokernel.π_desc]

/-- The identity square induces the identity of the chosen cokernel. -/
theorem cokernelMap_identity (hG : G ≤ H.comap g) :
    (identity f g F G H).cokernelMap hG hG = 𝟙 _ := by
  have hq : (identity f g F G H).compositeSquare.obstructionMap = LinearMap.id := by
    change (StrictnessSquare.identity (g.comp f) F H).obstructionMap = _
    exact StrictnessSquare.obstructionMap_identity
  have hq' : ModuleCat.ofHom
      (identity f g F G H).compositeSquare.obstructionMap = 𝟙 _ :=
    ModuleCat.hom_ext hq
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))).1
  rw [cokernelMap_π, hq', Category.id_comp, Category.comp_id]

/-- Composition of the original filtered squares gives composition on cokernels. -/
theorem cokernelMap_comp
    (T : FilteredCompositionSquare f' g' F' G' H' f'' g'' F'' G'' H'')
    (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') (hG'' : G'' ≤ H''.comap g'') :
    (S.comp T).cokernelMap hG hG'' = S.cokernelMap hG hG' ≫ T.cokernelMap hG' hG'' := by
  have hq : ModuleCat.ofHom (S.comp T).compositeSquare.obstructionMap =
      ModuleCat.ofHom S.compositeSquare.obstructionMap ≫
        ModuleCat.ofHom T.compositeSquare.obstructionMap := by
    apply ModuleCat.hom_ext
    change (S.compositeSquare.comp T.compositeSquare).obstructionMap = _
    exact S.compositeSquare.obstructionMap_comp T.compositeSquare
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))).1
  rw [cokernelMap_π, ← Category.assoc, cokernelMap_π, Category.assoc, cokernelMap_π]
  rw [hq, Category.assoc]

/-- The residual cokernel isomorphism intertwines the original square maps. -/
@[reassoc]
theorem residualCokernelIso_naturality
    (hF : F ≤ G.comap f) (hF' : F' ≤ G'.comap f')
    (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') :
    S.cokernelMap hG hG' ≫ (f'.compositionResidualCokernelIso g' F' G' H' hF' hG').hom =
      (f.compositionResidualCokernelIso g F G H hF hG).hom ≫
        ModuleCat.ofHom S.residualMap := by
  apply (cancel_epi
    (cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))).1
  calc
    cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) ≫
        S.cokernelMap hG hG' ≫
          (f'.compositionResidualCokernelIso g' F' G' H' hF' hG').hom =
        ModuleCat.ofHom S.compositeSquare.obstructionMap ≫
          cokernel.π (ModuleCat.ofHom (f'.compositionObstructionMap g' F' G' H' hG')) ≫
            (f'.compositionResidualCokernelIso g' F' G' H' hF' hG').hom := by
              rw [cokernelMap_π_assoc]
    _ = ModuleCat.ofHom S.compositeSquare.obstructionMap ≫
          ModuleCat.ofHom (f'.compositionResidualProjection g' F' G' H') := by
            rw [compositionResidualCokernelIso_π]
    _ = ModuleCat.ofHom (f.compositionResidualProjection g F G H) ≫
          ModuleCat.ofHom S.residualMap :=
            ModuleCat.hom_ext S.residualMap_projection.symm
    _ = cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) ≫
          (f.compositionResidualCokernelIso g F G H hF hG).hom ≫
            ModuleCat.ofHom S.residualMap := by
              rw [← Category.assoc, compositionResidualCokernelIso_π]

/-- The inverse residual isomorphism satisfies the same square. -/
@[reassoc]
theorem residualCokernelIso_inv_naturality
    (hF : F ≤ G.comap f) (hF' : F' ≤ G'.comap f')
    (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') :
    (f.compositionResidualCokernelIso g F G H hF hG).inv ≫ S.cokernelMap hG hG' =
      ModuleCat.ofHom S.residualMap ≫
        (f'.compositionResidualCokernelIso g' F' G' H' hF' hG').inv := by
  apply (cancel_mono (f'.compositionResidualCokernelIso g' F' G' H' hF' hG').hom).1
  simp only [Category.assoc, S.residualCokernelIso_naturality hF hF' hG hG',
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Cokernel transport is zero exactly when its actual residual map is zero. -/
theorem cokernelMap_eq_zero_iff
    (hF : F ≤ G.comap f) (hF' : F' ≤ G'.comap f')
    (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') :
    S.cokernelMap hG hG' = 0 ↔ ModuleCat.ofHom S.residualMap = 0 := by
  constructor
  · intro h
    apply (cancel_epi (f.compositionResidualCokernelIso g F G H hF hG).hom).1
    rw [comp_zero, ← S.residualCokernelIso_naturality hF hF' hG hG', h, zero_comp]
  · intro h
    apply (cancel_mono (f'.compositionResidualCokernelIso g' F' G' H' hF' hG').hom).1
    rw [zero_comp, S.residualCokernelIso_naturality hF hF' hG hG', h, comp_zero]

/-- A represented cokernel point is transported using the original source map. -/
theorem cokernelMap_π_mk
    (hG : G ≤ H.comap g) (hG' : G' ≤ H'.comap g') (x : H.comap (g.comp f)) :
    S.cokernelMap hG hG'
        (cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))
          (Submodule.Quotient.mk x)) =
      cokernel.π (ModuleCat.ofHom (f'.compositionObstructionMap g' F' G' H' hG'))
        (Submodule.Quotient.mk (S.compositeSquare.preimageMap x)) := by
  have h := congrArg
    (fun k : ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ⟶
      cokernel (ModuleCat.ofHom (f'.compositionObstructionMap g' F' G' H' hG')) =>
        k (Submodule.Quotient.mk x)) (S.cokernelMap_π hG hG')
  change S.cokernelMap hG hG'
      (cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))
        (Submodule.Quotient.mk x)) =
    cokernel.π (ModuleCat.ofHom (f'.compositionObstructionMap g' F' G' H' hG'))
      (S.compositeSquare.obstructionMap (Submodule.Quotient.mk x)) at h
  rw [StrictnessSquare.obstructionMap_mk] at h
  exact h

end LinearMap.FilteredCompositionSquare
