/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Right homology composition extending the actual canonical left-data owner

The existing actual public `ShortComplex.PreservesHomology` module supplies
left-data preservation composition and its local left-homology functor instance.
This file adds the corresponding actual right-data composition: its twice-mapped
cokernel cofork and kernel fork are the composite images of the originals.
Native preservation of one limiting cone or colimiting cocone supplies the
required classes, with the original induced arrow retained.

The right local functor consequence uses native `PreservesRightHomologyOf.mk'`.
Mapped native homology uses the canonical left instance and this right theorem.
No left-data proof, comparison factory, finite-exactness or global existence
result is duplicated.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.NativeLocalHomologyPreservationComposition

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  {S : ShortComplex C}

/-- Two successive actual preserved right homology data give preservation of
the original right datum by the composite. Its twice-mapped native cokernel
cofork and kernel fork are the actual composite images. Native `map_g'` retains
the original induced arrow when comparing the two kernel universal properties. -/
theorem rightData_isPreservedBy_comp (h : S.RightHomologyData)
    (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [h.IsPreservedBy F] [(h.map F).IsPreservedBy G] :
    h.IsPreservedBy (F ⋙ G) := by
  let d := (h.map F).map G
  refine { f := ?_, g' := ?_ }
  · apply preservesColimit_of_preserves_colimit_cocone h.hp
    exact (CokernelCofork.isColimitMapCoconeEquiv
      (CokernelCofork.ofπ h.p h.wp) (F ⋙ G)).symm d.hp
  · apply preservesLimit_of_preserves_limit_cone h.hι
    apply (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι (f := h.g') h.ι h.ι_g') (F ⋙ G)).symm
    have hd : IsLimit (KernelFork.ofι (f := d.g') d.ι d.ι_g') := d.hι
    simpa only [RightHomologyData.map_g'] using! hd

/-- Preservation of actual right homology composes under the corresponding
original and mapped local hypotheses. The native right datum and its actual
two-stage images earn the composite class, without an expected kernel model
or finite-exactness assumption on either coefficient functor. -/
theorem preservesRightHomologyOf_comp (S : ShortComplex C)
    (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [S.HasRightHomology] [F.PreservesRightHomologyOf S]
    [G.PreservesRightHomologyOf (S.map F)] :
    (F ⋙ G).PreservesRightHomologyOf S := by
  let h := S.rightHomologyData
  letI : h.IsPreservedBy (F ⋙ G) := rightData_isPreservedBy_comp h F G
  exact Functor.PreservesRightHomologyOf.mk' (F ⋙ G) h

/-- The actual composite image has native homology when the original complex
has homology and each successive functor preserves its actual left and right
homology. The composite preservation classes are earned above; this is a
local mapped-data consequence, not an unbounded resolution-existence claim. -/
theorem hasHomology_map_comp (S : ShortComplex C)
    (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [S.HasHomology] [F.PreservesLeftHomologyOf S] [F.PreservesRightHomologyOf S]
    [G.PreservesLeftHomologyOf (S.map F)] [G.PreservesRightHomologyOf (S.map F)] :
    (S.map (F ⋙ G)).HasHomology := by
  letI : (F ⋙ G).PreservesLeftHomologyOf S := by infer_instance
  letI : (F ⋙ G).PreservesRightHomologyOf S := preservesRightHomologyOf_comp S F G
  infer_instance

end CategoryTheory.ShortComplex.NativeLocalHomologyPreservationComposition
