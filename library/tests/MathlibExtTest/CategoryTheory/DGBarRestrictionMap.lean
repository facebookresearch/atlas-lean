/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGBarCounit
import MathlibExt.CategoryTheory.DGBarRestrictionMap

/-!
# Tests for the bar restriction map

The map applies the DG functor to both Hom factors of a path with one intermediate vertex, it is
the only module morphism with the prescribed values on bar paths, and it feeds the bar counit.
-/

set_option backward.isDefEq.respectTransparency false

namespace MathlibExtTest.CategoryTheory.DGBarRestrictionMap

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable (k : Type u) [Field k] (A B : DGCat k) (f : A ⟶ B) (T : EnvelopingMap f)
  (R : RestrictionModel T.functor) (DA : EnvelopingModuleModel (diagonal A))
  (DB : EnvelopingModuleModel (diagonal B)) (FA : FreeDiagonalSystem A)
  (FB : FreeDiagonalSystem B) (PA : BarDiagonalModel DA FA) (PB : BarDiagonalModel DB FB)

-- On the path `y → z → x` the map sends `g ⊗ g'` to `f g ⊗ f g'`, with no sign.
example (x z : A) (y : Aᵒᵖ) (i j r : ℤ) (h : i + j = r + ((0 : ℕ) : ℤ))
    (g : DGHom k i y.unop z) (g' : DGHom k j z x) :
    (PB.termIso (f.obj x) (op (f.obj y.unop)) r).hom
      ((restrictionValueIso T R PB.module x y).hom.f r
        ((moduleComponent (dg_bar_restriction_map k A B f T R DA DB FA FB PA PB).map
            (moduleIndex A A x y)).f r
          ((PA.termIso x y r).inv (includeDiagonal A x y r 0
            ((Sigma.ι (fun w : PathVertices A 0 => pathTensor A y.unop w.val x) ⟨[z], rfl⟩).f _
              (tensorElement (dgHomComplex k y.unop z) (dgHomComplex k z x ⊗ 𝟙_ (Cochains k)) h g
                ((ρ_ (dgHomComplex k z x)).inv.f j g'))))))) =
      includeDiagonal B (f.obj x) (op (f.obj y.unop)) r 0
        ((Sigma.ι (fun w : PathVertices B 0 => pathTensor B (f.obj y.unop) w.val (f.obj x))
            ⟨[f.obj z], rfl⟩).f _
          (tensorElement (dgHomComplex k (f.obj y.unop) (f.obj z))
            (dgHomComplex k (f.obj z) (f.obj x) ⊗ 𝟙_ (Cochains k)) h (f.dgMap i g)
              ((ρ_ (dgHomComplex k (f.obj z) (f.obj x))).inv.f j (f.dgMap j g')))) := by
  have hg : (f.map z x ⊗ₘ 𝟙 (𝟙_ (Cochains k))).f j ((ρ_ (dgHomComplex k z x)).inv.f j g') =
      (ρ_ (dgHomComplex k (f.obj z) (f.obj x))).inv.f j (f.dgMap j g') := by
    rw [tensorHom_id, f.dgMap_apply]
    exact (congrArg (fun a => a.f j g') (rightUnitor_inv_naturality (f.map z x))).symm
  refine ((dg_bar_restriction_map k A B f T R DA DB FA FB PA PB).normalized x y r 0 ⟨[z], rfl⟩
    _).trans (congrArg (fun w => includeDiagonal B (f.obj x) (op (f.obj y.unop)) r 0
      ((Sigma.ι (fun w : PathVertices B 0 => pathTensor B (f.obj y.unop) w.val (f.obj x))
        ⟨[f.obj z], rfl⟩).f _ w)) ?_)
  rw [← hg, f.dgMap_apply]
  exact HomologicalComplex.ι_tensorHom_apply (f.map y.unop z) (f.map z x ⊗ₘ 𝟙 _) i j _ h g _

-- The values on bar paths determine the module morphism.
example (F : BarRestrictionMapModel f T R PA PB) :
    F.map = (dg_bar_restriction_map k A B f T R DA DB FA FB PA PB).map := by
  refine DGNatTrans.ext_dgApp fun X => Cochain.ext₀ _ _ fun r => ?_
  let x : A := X.unop.1.unop
  let y : Aᵒᵖ := op X.unop.2
  change (moduleComponent F.map (moduleIndex A A x y)).f r =
    (moduleComponent (dg_bar_restriction_map k A B f T R DA DB FA FB PA PB).map
      (moduleIndex A A x y)).f r
  rw [← cancel_epi (PA.termIso x y r).inv,
    ← cancel_mono ((restrictionValueIso T R PB.module x y).hom.f r),
    ← cancel_mono (PB.termIso (f.obj x) (op (f.obj y.unop)) r).hom]
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun n => ?_)
  refine congrArg ModuleCat.Hom.hom (Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit
      (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (r + (n : ℤ)))
      fun w : PathVertices A n => pathTensor A y.unop w.val x)
    (ModuleCat.ofHom (includeDiagonal A x y r n) ≫ _)
    (ModuleCat.ofHom (includeDiagonal A x y r n) ≫ _) fun v => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  exact (F.normalized x y r n v z).trans
    ((dg_bar_restriction_map k A B f T R DA DB FA FB PA PB).normalized x y r n v z).symm

-- The constructed map has a bar counit under every enriched induction adjunction.
noncomputable example (L : ExtensionModel T.functor R) :
    BarCounitModel L (dg_bar_restriction_map k A B f T R DA DB FA FB PA PB) :=
  barCounit L _

end MathlibExtTest.CategoryTheory.DGBarRestrictionMap
