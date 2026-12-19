/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramCocones
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelFamilies

/-!
# Residual cocones of filtered compositions

Filtration-compatible maps give the existing comparison and residual
transformations. Their quotient cofork is pointwise colimiting. Pulling it
back along any functor into the filtration preorder gives a cokernel diagram
of that functor's shape. Compatible source cocones descend uniquely, with
the quotient-class formula on each original preimage representative.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uP uI vJ uJ

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (mF : Monotone F) (mG : Monotone G) (mH : Monotone H)
  (hsource : ∀ i, F i ≤ (G i).comap f) (hcomp : ∀ i, G i ≤ (H i).comap g)

/-- The existing comparison and residual transformations form a diagram cofork. -/
def compositionResidualDiagramCofork :
    CokernelCofork (f.compositionObstructionTransformation g F G H mF mG mH hcomp) :=
  CokernelCofork.ofπ (f.compositionResidualTransformation g F G H mF mG mH)
    (f.compositionTransformations_zero g F G H mF mG mH hcomp)

/-- Each evaluated residual cofork is the native cokernel supplied by the original quotient row. -/
def compositionResidualDiagramCofork_pointwiseIsColimit (i : I) :
    IsColimit ((f.compositionResidualDiagramCofork g F G H mF mG mH hcomp).map
      ((evaluation I (ModuleCat.{uM} R)).obj i)) := by
  simpa only [compositionResidualDiagramCofork, CokernelCofork.map,
    compositionObstructionTransformation, compositionResidualTransformation] using
    f.compositionResidualIsCokernel g (F i) (G i) (H i) (hsource i) (hcomp i)

/-- The residual cofork is colimiting in the functor category. -/
def compositionResidualDiagramCoforkIsColimit :
    IsColimit (f.compositionResidualDiagramCofork g F G H mF mG mH hcomp) :=
  CokernelDiagram.pointwiseIsColimit
    (f.compositionResidualDiagramCofork g F G H mF mG mH hcomp)
    (f.compositionResidualDiagramCofork_pointwiseIsColimit g F G H mF mG mH hsource hcomp)

variable {J : Type uJ} [Category.{vJ} J] (r : J ⥤ I)

/-- An arbitrary diagram selecting filtration levels inherits the residual cofork. -/
def compositionResidualCoforkAlong :
    CokernelCofork (Functor.whiskerLeft r
      (f.compositionObstructionTransformation g F G H mF mG mH hcomp)) :=
  (f.compositionResidualDiagramCofork g F G H mF mG mH hcomp).map
    ((Functor.whiskeringLeft J I (ModuleCat.{uM} R)).obj r)

/-- Each point of a selected diagram retains the original residual cokernel. -/
def compositionResidualCoforkAlong_pointwiseIsColimit (j : J) :
    IsColimit ((f.compositionResidualCoforkAlong g F G H mF mG mH hcomp r).map
      ((evaluation J (ModuleCat.{uM} R)).obj j)) := by
  simpa only [compositionResidualCoforkAlong, CokernelCofork.map] using
    f.compositionResidualDiagramCofork_pointwiseIsColimit g F G H mF mG mH
      hsource hcomp (r.obj j)

/-- Every compatible source cocone factors through the selected residual diagram. -/
def compositionResidualCoconeDesc
    (s : Cocone (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH))
    (hs : Functor.whiskerLeft r
      (f.compositionObstructionTransformation g F G H mF mG mH hcomp) ≫ s.ι = 0) :
    Cocone (r ⋙ f.compositionResidualDiagram g F G H mF mG mH) :=
  CokernelDiagram.descCocone
    (f.compositionResidualCoforkAlong g F G H mF mG mH hcomp r)
    (f.compositionResidualCoforkAlong_pointwiseIsColimit g F G H mF mG mH
      hsource hcomp r) s hs

/-- The descended residual cocone retains the source cocone's target object. -/
@[simp]
theorem compositionResidualCoconeDesc_pt
    (s : Cocone (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH))
    (hs : Functor.whiskerLeft r
      (f.compositionObstructionTransformation g F G H mF mG mH hcomp) ≫ s.ι = 0) :
    (f.compositionResidualCoconeDesc g F G H mF mG mH hsource hcomp r s hs).pt = s.pt :=
  rfl

/-- Precomposing the residual cocone with the quotient projection recovers the given legs. -/
theorem compositionResidualCoconeDesc_projection
    (s : Cocone (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH))
    (hs : Functor.whiskerLeft r
      (f.compositionObstructionTransformation g F G H mF mG mH hcomp) ≫ s.ι = 0) :
    Functor.whiskerLeft r (f.compositionResidualTransformation g F G H mF mG mH) ≫
        (f.compositionResidualCoconeDesc g F G H mF mG mH hsource hcomp r s hs).ι = s.ι :=
  CokernelDiagram.π_descCocone
    (f.compositionResidualCoforkAlong g F G H mF mG mH hcomp r)
    (f.compositionResidualCoforkAlong_pointwiseIsColimit g F G H mF mG mH
      hsource hcomp r) s hs

/-- A descended residual leg sends a preimage class to its original source-cocone value. -/
theorem compositionResidualCoconeDesc_mk
    (s : Cocone (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH))
    (hs : Functor.whiskerLeft r
      (f.compositionObstructionTransformation g F G H mF mG mH hcomp) ≫ s.ι = 0)
    (j : J) (x : (H (r.obj j)).comap (g.comp f)) :
    (f.compositionResidualCoconeDesc g F G H mF mG mH hsource hcomp r s hs).ι.app j
        (Submodule.Quotient.mk x : f.CompositionResidual g (F (r.obj j)) (G (r.obj j))
          (H (r.obj j))) =
      s.ι.app j (Submodule.Quotient.mk x) := by
  have h := congrArg (fun t => t.app j)
    (f.compositionResidualCoconeDesc_projection g F G H mF mG mH hsource hcomp r s hs)
  have hv := congrArg (fun a => a (Submodule.Quotient.mk x)) h
  change (f.compositionResidualCoconeDesc g F G H mF mG mH hsource hcomp r s hs).ι.app j
      (f.compositionResidualProjection g (F (r.obj j)) (G (r.obj j)) (H (r.obj j))
        (Submodule.Quotient.mk x)) = s.ι.app j (Submodule.Quotient.mk x) at hv
  rw [compositionResidualProjection_mk] at hv
  exact hv

/-- The compatible source cocone uniquely determines the residual legs. -/
theorem compositionResidualCoconeDesc_unique
    (s : Cocone (r ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH))
    (hs : Functor.whiskerLeft r
      (f.compositionObstructionTransformation g F G H mF mG mH hcomp) ≫ s.ι = 0)
    (q : r ⋙ f.compositionResidualDiagram g F G H mF mG mH ⟶
      (Functor.const J).obj s.pt)
    (hq : Functor.whiskerLeft r (f.compositionResidualTransformation g F G H mF mG mH) ≫
      q = s.ι) :
    q = (f.compositionResidualCoconeDesc g F G H mF mG mH hsource hcomp r s hs).ι :=
  CokernelDiagram.descCocone_legs_unique
    (f.compositionResidualCoforkAlong g F G H mF mG mH hcomp r)
    (f.compositionResidualCoforkAlong_pointwiseIsColimit g F G H mF mG mH
      hsource hcomp r) s hs q hq

end LinearMap
