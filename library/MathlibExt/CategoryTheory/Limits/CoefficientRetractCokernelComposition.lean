/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelComparisonArrow

/-!
# Composition of actual coefficient-retract cokernel maps

For original natural retracts F◁G◁H and one actual arrow f, the native
cokernel.map induced by composite coefficient components equals the composite of
the two native maps. Original coefficient order and naturality squares are
retained. This is coherence of the existing actual cokernel retract maps, without
a new quotient-map or expected cokernel-comparison factory.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G H : C ⥤ D} (r : Retract F G) (s : Retract G H)
  {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)] [HasCokernel (H.map f)]

/-- **Native cokernel maps respect the actual composite coefficient inclusion.**
For r,s and f, composite inclusion r.i;s.i on original X,Y gives one
native cokernel map. Its original π characteristic equals the composite of
the two actual coefficient-cokernel inclusions, so epimorphic π cancels to
prove equality without an expected composition result supplied as data.

Source: derived here.
-/
theorem coefficientCokernelInclusion_comp :
    cokernel.map (F.map f) (H.map f)
        ((r.i ≫ s.i).app X) ((r.i ≫ s.i).app Y)
          ((r.i ≫ s.i).naturality f) =
      (coefficientCokernelRetract r f).i ≫ (coefficientCokernelRetract s f).i := by
  apply (cancel_epi (cokernel.π (F.map f))).mp
  simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc, NatTrans.comp_app]

/-- **Native cokernel maps respect the actual reversed composite coefficient retraction.**
For r:F◁G,s:G◁H, reverse components are s.r;r.r. Their native
cokernel map has the original H→F direction, equal to the reverse composition
of actual H→G and G→F maps. Native quotient π characteristics retain
coefficient order without a desired comparison or inverse map outcome.

Source: derived here.
-/
theorem coefficientCokernelRetraction_comp :
    cokernel.map (H.map f) (F.map f)
        ((s.r ≫ r.r).app X) ((s.r ≫ r.r).app Y)
          ((s.r ≫ r.r).naturality f) =
      (coefficientCokernelRetract s f).r ≫ (coefficientCokernelRetract r f).r := by
  apply (cancel_epi (cokernel.π (H.map f))).mp
  simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc, NatTrans.comp_app]

/-- **The actual two-step coefficient cokernel retract has its literal original identity.**
For r,s, native object retract maps satisfy i_r;i_s;r_s;r_r=id on coker(Ff).
The two original cokernel retract identities reduce this equation with
associativity; no coefficient isomorphism or expected comparison result is assumed.

Source: derived here.
-/
theorem coefficientCokernel_two_step_retract :
    ((coefficientCokernelRetract r f).i ≫ (coefficientCokernelRetract s f).i) ≫
        ((coefficientCokernelRetract s f).r ≫ (coefficientCokernelRetract r f).r) =
      𝟙 (cokernel (F.map f)) := by
  rw [Category.assoc, ← Category.assoc (coefficientCokernelRetract s f).i
    (coefficientCokernelRetract s f).r (coefficientCokernelRetract r f).r,
    (coefficientCokernelRetract s f).retract, Category.id_comp,
    (coefficientCokernelRetract r f).retract]

end CategoryTheory.Limits.WeightedKernel
