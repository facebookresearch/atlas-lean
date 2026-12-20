/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefect
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonComposition

/-!
# Defects of a two-stage homology comparison

The public composition formula identifies the comparison for `F ⋙ G` with
the image under `G` of the first comparison followed by the second comparison.
Native kernels and cokernels therefore give the two-stage defect maps. The
map from `G` of the first kernel retains its native kernel comparison, which
need not be invertible. Right exactness supplies the cokernel-preservation
isomorphism used on the other side.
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
  [PreservesFiniteColimits F] [PreservesFiniteColimits G] (S : ShortComplex C)

/-- The first-stage kernel is taken after the actual coefficient functor `G`. -/
abbrev mappedFirstKernel : E := kernel (G.map (homologyCokernelComparison S F))

/-- The first-stage cokernel is taken after that same actual functor. -/
abbrev mappedFirstCokernel : E := cokernel (G.map (homologyCokernelComparison S F))

/-- A first-stage kernel class enters the kernel of the composite comparison. -/
def firstKernelIntoComposite : mappedFirstKernel F G S ⟶ kernelObj (F ⋙ G) S :=
  kernel.lift (homologyCokernelComparison S (F ⋙ G))
    (kernel.ι (G.map (homologyCokernelComparison S F))) (by
      rw [homologyCokernelComparison_comp, ← Category.assoc, kernel.condition, zero_comp])

/-- A composite kernel class maps through the first comparison into the second-stage kernel. -/
def kernelCompositeToSecond : kernelObj (F ⋙ G) S ⟶ kernelObj G (S.map F) :=
  kernel.lift (homologyCokernelComparison (S.map F) G)
    (kernel.ι (homologyCokernelComparison S (F ⋙ G)) ≫
      G.map (homologyCokernelComparison S F)) (by
      rw [Category.assoc, ← homologyCokernelComparison_comp, kernel.condition])

/-- The actual image of the original kernel enters through the native kernel comparison. -/
def mappedKernelToComposite : G.obj (kernelObj F S) ⟶ kernelObj (F ⋙ G) S :=
  kernelComparison (homologyCokernelComparison S F) G ≫ firstKernelIntoComposite F G S

/-- The first-stage cokernel enters the composite cokernel through the second comparison. -/
def firstCokernelIntoComposite : mappedFirstCokernel F G S ⟶ cokernelObj (F ⋙ G) S :=
  cokernel.desc (G.map (homologyCokernelComparison S F))
    (homologyCokernelComparison (S.map F) G ≫
      cokernel.π (homologyCokernelComparison S (F ⋙ G))) (by
      rw [← Category.assoc, ← homologyCokernelComparison_comp, cokernel.condition])

/-- The composite cokernel projects to the cokernel of the second comparison. -/
def cokernelCompositeToSecond : cokernelObj (F ⋙ G) S ⟶ cokernelObj G (S.map F) :=
  cokernel.desc (homologyCokernelComparison S (F ⋙ G))
    (cokernel.π (homologyCokernelComparison (S.map F) G)) (by
      rw [homologyCokernelComparison_comp, Category.assoc, cokernel.condition, comp_zero])

/-- Right exactness transports the original cokernel into the composite defect. -/
def mappedCokernelIntoComposite : G.obj (cokernelObj F S) ⟶ cokernelObj (F ⋙ G) S :=
  inv (cokernelComparison (homologyCokernelComparison S F) G) ≫
    firstCokernelIntoComposite F G S

/-- The first-stage kernel inclusion retains its original native inclusion. -/
@[reassoc (attr := simp)]
lemma firstKernelIntoComposite_ι :
    firstKernelIntoComposite F G S ≫ kernel.ι (homologyCokernelComparison S (F ⋙ G)) =
      kernel.ι (G.map (homologyCokernelComparison S F)) := by
  dsimp only [firstKernelIntoComposite]
  rw [kernel.lift_ι]

/-- The second-stage kernel value is the original composite class followed by the first map. -/
@[reassoc (attr := simp)]
lemma kernelCompositeToSecond_ι :
    kernelCompositeToSecond F G S ≫ kernel.ι (homologyCokernelComparison (S.map F) G) =
      kernel.ι (homologyCokernelComparison S (F ⋙ G)) ≫
        G.map (homologyCokernelComparison S F) := by
  dsimp only [kernelCompositeToSecond]
  rw [kernel.lift_ι]

/-- The map from `G` of the original kernel retains the actual mapped inclusion. -/
@[reassoc (attr := simp)]
lemma mappedKernelToComposite_ι :
    mappedKernelToComposite F G S ≫ kernel.ι (homologyCokernelComparison S (F ⋙ G)) =
      G.map (kernel.ι (homologyCokernelComparison S F)) := by
  dsimp only [mappedKernelToComposite]
  rw [Category.assoc, firstKernelIntoComposite_ι, kernelComparison_comp_ι]

/-- The first-stage cokernel map is characterized on the actual quotient projection. -/
@[reassoc (attr := simp)]
lemma π_firstCokernelIntoComposite :
    cokernel.π (G.map (homologyCokernelComparison S F)) ≫
        firstCokernelIntoComposite F G S =
      homologyCokernelComparison (S.map F) G ≫
        cokernel.π (homologyCokernelComparison S (F ⋙ G)) := by
  dsimp only [firstCokernelIntoComposite]
  rw [cokernel.π_desc]

/-- The second-stage cokernel map retains its native quotient projection. -/
@[reassoc (attr := simp)]
lemma π_cokernelCompositeToSecond :
    cokernel.π (homologyCokernelComparison S (F ⋙ G)) ≫ cokernelCompositeToSecond F G S =
      cokernel.π (homologyCokernelComparison (S.map F) G) := by
  dsimp only [cokernelCompositeToSecond]
  rw [cokernel.π_desc]

/-- The original mapped quotient reaches the composite cokernel through the second comparison. -/
@[reassoc (attr := simp)]
lemma map_π_mappedCokernelIntoComposite :
    G.map (cokernel.π (homologyCokernelComparison S F)) ≫ mappedCokernelIntoComposite F G S =
      homologyCokernelComparison (S.map F) G ≫
        cokernel.π (homologyCokernelComparison S (F ⋙ G)) := by
  dsimp only [mappedCokernelIntoComposite]
  rw [← π_comp_cokernelComparison, Category.assoc, IsIso.hom_inv_id_assoc,
    π_firstCokernelIntoComposite]

/-- The two kernel-stage maps have zero composite by the actual first comparison. -/
@[reassoc (attr := simp)]
lemma firstKernel_comp_second :
    firstKernelIntoComposite F G S ≫ kernelCompositeToSecond F G S = 0 := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison (S.map F) G))).1
  simp only [Category.assoc, kernelCompositeToSecond_ι, firstKernelIntoComposite_ι_assoc,
    kernel.condition, zero_comp]

/-- The two cokernel-stage maps have zero composite by the actual second comparison. -/
@[reassoc (attr := simp)]
lemma firstCokernel_comp_second :
    firstCokernelIntoComposite F G S ≫ cokernelCompositeToSecond F G S = 0 := by
  apply (cancel_epi (cokernel.π (G.map (homologyCokernelComparison S F)))).1
  simp only [Category.assoc, π_firstCokernelIntoComposite_assoc, π_cokernelCompositeToSecond,
    cokernel.condition, comp_zero]

/-- The original mapped kernel also has zero image in the second-stage kernel. -/
@[reassoc (attr := simp)]
lemma mappedKernel_comp_second :
    mappedKernelToComposite F G S ≫ kernelCompositeToSecond F G S = 0 := by
  dsimp only [mappedKernelToComposite]
  rw [Category.assoc, firstKernel_comp_second, comp_zero]

/-- The original mapped cokernel has zero image in the second-stage cokernel. -/
@[reassoc (attr := simp)]
lemma mappedCokernel_comp_second :
    mappedCokernelIntoComposite F G S ≫ cokernelCompositeToSecond F G S = 0 := by
  dsimp only [mappedCokernelIntoComposite]
  rw [Category.assoc, firstCokernel_comp_second, comp_zero]

end CategoryTheory.ShortComplex.HomologyComparisonDefect
