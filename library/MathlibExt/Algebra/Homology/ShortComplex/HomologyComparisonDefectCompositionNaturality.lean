/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectComposition

/-!
# Original row maps commute with the two-stage defect maps

The original row naturality square of the first comparison is mapped by `G`.
It controls both maps to the composite kernel and from it to the second kernel.
The composite cokernel projection also commutes with the original row map.
These equations retain the actual image of the first comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G]
  {S T : ShortComplex C} (φ : S ⟶ T)

/-- The actual mapped first kernel enters the composite naturally in the original row. -/
@[reassoc]
lemma mappedKernelToComposite_naturality :
    G.map (mapKernel F φ) ≫ mappedKernelToComposite F G T =
      mappedKernelToComposite F G S ≫ mapKernel (F ⋙ G) φ := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison T (F ⋙ G)))).1
  simp only [Category.assoc, mappedKernelToComposite_ι, mappedKernelToComposite_ι_assoc,
    mapKernel_ι]
  change G.map (mapKernel F φ) ≫ G.map (kernel.ι (homologyCokernelComparison T F)) =
    G.map (kernel.ι (homologyCokernelComparison S F)) ≫ G.map (F.map (homologyMap φ))
  rw [← G.map_comp, mapKernel_ι, G.map_comp]

/-- The original row map also commutes with the map to the second-stage kernel. -/
@[reassoc]
lemma kernelCompositeToSecond_naturality :
    kernelCompositeToSecond F G S ≫ mapKernel G (F.mapShortComplex.map φ) =
      mapKernel (F ⋙ G) φ ≫ kernelCompositeToSecond F G T := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison (T.map F) G))).1
  simp only [Category.assoc, mapKernel_ι, mapKernel_ι_assoc,
    kernelCompositeToSecond_ι, kernelCompositeToSecond_ι_assoc]
  change kernel.ι (homologyCokernelComparison S (F ⋙ G)) ≫
      G.map (homologyCokernelComparison S F) ≫ G.map (homologyMap (F.mapShortComplex.map φ)) =
    kernel.ι (homologyCokernelComparison S (F ⋙ G)) ≫
      G.map (F.map (homologyMap φ)) ≫ G.map (homologyCokernelComparison T F)
  have h := G.congr_map (homologyCokernelComparison_naturality F φ).symm
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun f => kernel.ι (homologyCokernelComparison S (F ⋙ G)) ≫ f) h

/-- The native composite-cokernel projection is natural in the original row. -/
@[reassoc]
lemma cokernelCompositeToSecond_naturality :
    cokernelCompositeToSecond F G S ≫ mapCokernel G (F.mapShortComplex.map φ) =
      mapCokernel (F ⋙ G) φ ≫ cokernelCompositeToSecond F G T := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S (F ⋙ G)))).1
  simp only [Category.assoc, π_cokernelCompositeToSecond,
    π_cokernelCompositeToSecond_assoc, π_mapCokernel, π_mapCokernel_assoc]

end CategoryTheory.ShortComplex.HomologyComparisonDefect
