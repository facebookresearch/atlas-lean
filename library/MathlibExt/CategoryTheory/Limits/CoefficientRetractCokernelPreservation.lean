/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientKernelRetract
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels

/-!
# Actual cokernel preservation descends through natural coefficient retracts

The native kernel-preservation counterpart is already published. For a natural
retract F of a zero-preserving coefficient functor G, if G preserves the
cokernel of one actual original arrow, the mapped original F-cokernel cofork
is colimit. Descend an annihilating arrow through the actual coefficient
retraction, the native G-cokernel colimit, and original inclusion. This proves
preservation without a target cokernel or expected comparison isomorphism premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} (r : Retract F G)
  {X Y : C} (f : X ⟶ Y) [HasCokernel f]

/-- **The actual F-image of an original cokernel cofork is colimit under a coefficient retract.**
For actual r:F◁G and an original f whose cokernel is preserved by G,
an arrow h:F(Y)→Z killing F(f) is first precomposed by r_Y. Native
G-cokernel descent gives G(coker f)→Z, then original inclusion i_Q gives
a map F(coker f)→Z. Its factorization and uniqueness use actual naturality
and i;r=id, with no target cokernel or expected iso supplied as a premise.

Source: derived here.
-/
def mappedOriginalCokernelCofork_coefficientRetract
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair f 0) G] :
    IsColimit (CokernelCofork.ofπ (F.map (cokernel.π f))
      (by rw [← F.map_comp, cokernel.condition, F.map_zero])) := by
  let hG := isColimitOfHasCokernelOfPreservesColimit G f
  let descG : ∀ {Z : D} (h : F.obj Y ⟶ Z) (_ : F.map f ≫ h = 0),
      {u : G.obj (cokernel f) ⟶ Z // G.map (cokernel.π f) ≫ u = r.r.app Y ≫ h} :=
    fun {Z} h hh => CokernelCofork.IsColimit.desc' hG (r.r.app Y ≫ h) (by
      rw [← Category.assoc, r.r.naturality f, Category.assoc, hh, comp_zero])
  refine CokernelCofork.IsColimit.ofπ (F.map (cokernel.π f))
    (by rw [← F.map_comp, cokernel.condition, F.map_zero])
    (fun {Z} h hh => r.i.app (cokernel f) ≫ (descG h hh).1) ?_ ?_
  · intro Z h hh
    calc
      F.map (cokernel.π f) ≫ (r.i.app (cokernel f) ≫ (descG h hh).1) =
          (r.i.app Y ≫ G.map (cokernel.π f)) ≫ (descG h hh).1 := by
            rw [← Category.assoc, r.i.naturality (cokernel.π f)]
      _ = r.i.app Y ≫ (r.r.app Y ≫ h) := by
            rw [Category.assoc, (descG h hh).2]
      _ = h := by rw [← Category.assoc, Retract.retract_app, Category.id_comp]
  · intro Z h hh m hm
    have hmG : G.map (cokernel.π f) ≫ (r.r.app (cokernel f) ≫ m) = r.r.app Y ≫ h := by
      rw [← Category.assoc, r.r.naturality (cokernel.π f), Category.assoc, hm]
    have hu : r.r.app (cokernel f) ≫ m = (descG h hh).1 := by
      apply Cofork.IsColimit.hom_ext hG
      change G.map (cokernel.π f) ≫ (r.r.app (cokernel f) ≫ m) =
        G.map (cokernel.π f) ≫ (descG h hh).1
      rw [hmG, (descG h hh).2]
    calc
      m = (r.i.app (cokernel f) ≫ r.r.app (cokernel f)) ≫ m := by
        rw [Retract.retract_app, Category.id_comp]
      _ = r.i.app (cokernel f) ≫ (r.r.app (cokernel f) ≫ m) := Category.assoc _ _ _
      _ = r.i.app (cokernel f) ≫ (descG h hh).1 := by rw [hu]

/-- **Preservation of one actual original cokernel descends through a natural coefficient retract.**
For r:F◁G with G preserving zero and the original cokernel of f, native
coefficient-retract zero preservation and the actual mapped colimit cofork
prove F preserves that same diagram. No existence of coker(Ff), expected
comparison isomorphism or global right-exactness outcome is assumed.

Source: derived here.
-/
theorem preservesCokernel_coefficientRetract [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair f 0) G] : PreservesColimit (parallelPair f 0) F := by
  letI : F.PreservesZeroMorphisms := coefficientRetract_preservesZero r
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  exact (CokernelCofork.isColimitMapCoconeEquiv
    (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) F).symm
      (mappedOriginalCokernelCofork_coefficientRetract r f)

end CategoryTheory.Limits.WeightedKernel
