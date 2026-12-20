/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectComposition
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exact middle terms of two-stage defect sequences

For the actual factorization of a composite homology comparison, the first
kernel is the kernel of the map from the composite kernel to the second kernel.
Dually, the second cokernel is the cokernel of the map from the first cokernel
to the composite cokernel. Both universal properties construct their lifts and
descents from the original native kernel and cokernel maps.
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

/-- The native kernel-stage maps form a short complex. -/
def kernelCompositionRow : ShortComplex E :=
  ShortComplex.mk (firstKernelIntoComposite F G S) (kernelCompositeToSecond F G S)
    (firstKernel_comp_second F G S)

/-- The native cokernel-stage maps form its dual short complex. -/
def cokernelCompositionRow : ShortComplex E :=
  ShortComplex.mk (firstCokernelIntoComposite F G S) (cokernelCompositeToSecond F G S)
    (firstCokernel_comp_second F G S)

/-- A composite kernel map killed by the second stage lifts into the first native kernel. -/
def liftFirstKernel {W : E} (k : W ⟶ kernelObj (F ⋙ G) S)
    (hk : k ≫ kernelCompositeToSecond F G S = 0) : W ⟶ mappedFirstKernel F G S :=
  kernel.lift (G.map (homologyCokernelComparison S F))
    (k ≫ kernel.ι (homologyCokernelComparison S (F ⋙ G))) (by
      have h := congrArg (fun t => t ≫
        kernel.ι (homologyCokernelComparison (S.map F) G)) hk
      simpa only [Category.assoc, kernelCompositeToSecond_ι, zero_comp] using h)

/-- The constructed first-stage kernel lift recovers the original composite class. -/
@[reassoc (attr := simp)]
lemma liftFirstKernel_fac {W : E} (k : W ⟶ kernelObj (F ⋙ G) S)
    (hk : k ≫ kernelCompositeToSecond F G S = 0) :
    liftFirstKernel F G S k hk ≫ firstKernelIntoComposite F G S = k := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison S (F ⋙ G)))).1
  dsimp only [liftFirstKernel]
  rw [Category.assoc, firstKernelIntoComposite_ι, kernel.lift_ι]

/-- The first-stage kernel lift is unique by its actual native inclusion. -/
lemma liftFirstKernel_unique {W : E} (k : W ⟶ kernelObj (F ⋙ G) S)
    (hk : k ≫ kernelCompositeToSecond F G S = 0) (m : W ⟶ mappedFirstKernel F G S)
    (hm : m ≫ firstKernelIntoComposite F G S = k) : m = liftFirstKernel F G S k hk := by
  apply (cancel_mono (kernel.ι (G.map (homologyCokernelComparison S F)))).1
  dsimp only [liftFirstKernel]
  simpa only [Category.assoc, firstKernelIntoComposite_ι, kernel.lift_ι] using
    congrArg (fun t => t ≫ kernel.ι (homologyCokernelComparison S (F ⋙ G))) hm

/-- The first-stage inclusion is the kernel of the actual second-stage map. -/
def kernelCompositionIsKernel :
    IsLimit (KernelFork.ofι (firstKernelIntoComposite F G S)
      (firstKernel_comp_second F G S)) :=
  KernelFork.IsLimit.ofι (firstKernelIntoComposite F G S) (firstKernel_comp_second F G S)
    (fun k hk => liftFirstKernel F G S k hk)
    (fun k hk => liftFirstKernel_fac F G S k hk)
    (fun k hk m hm => liftFirstKernel_unique F G S k hk m hm)

/-- The actual kernel-stage sequence is exact at the composite kernel defect. -/
lemma kernelCompositionRow_exact : (kernelCompositionRow F G S).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (kernelCompositionIsKernel F G S)

/-- A map from the composite cokernel killed on the first stage descends from
the second cokernel. -/
def descendSecondCokernel {W : E} (k : cokernelObj (F ⋙ G) S ⟶ W)
    (hk : firstCokernelIntoComposite F G S ≫ k = 0) : cokernelObj G (S.map F) ⟶ W :=
  cokernel.desc (homologyCokernelComparison (S.map F) G)
    (cokernel.π (homologyCokernelComparison S (F ⋙ G)) ≫ k) (by
      have h := congrArg (fun t => cokernel.π (G.map (homologyCokernelComparison S F)) ≫ t) hk
      simpa only [Category.assoc, π_firstCokernelIntoComposite_assoc, comp_zero] using h)

/-- The constructed second-stage descent recovers the original composite-cokernel map. -/
@[reassoc (attr := simp)]
lemma descendSecondCokernel_fac {W : E} (k : cokernelObj (F ⋙ G) S ⟶ W)
    (hk : firstCokernelIntoComposite F G S ≫ k = 0) :
    cokernelCompositeToSecond F G S ≫ descendSecondCokernel F G S k hk = k := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S (F ⋙ G)))).1
  dsimp only [descendSecondCokernel]
  rw [← Category.assoc, π_cokernelCompositeToSecond, cokernel.π_desc]

/-- The second-stage descent is unique on its actual native quotient projection. -/
lemma descendSecondCokernel_unique {W : E} (k : cokernelObj (F ⋙ G) S ⟶ W)
    (hk : firstCokernelIntoComposite F G S ≫ k = 0) (m : cokernelObj G (S.map F) ⟶ W)
    (hm : cokernelCompositeToSecond F G S ≫ m = k) :
    m = descendSecondCokernel F G S k hk := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison (S.map F) G))).1
  dsimp only [descendSecondCokernel]
  simpa only [← Category.assoc, π_cokernelCompositeToSecond, cokernel.π_desc] using
    congrArg (fun t => cokernel.π (homologyCokernelComparison S (F ⋙ G)) ≫ t) hm

/-- The second-stage projection is the cokernel of the actual first-stage map. -/
def cokernelCompositionIsCokernel :
    IsColimit (CokernelCofork.ofπ (cokernelCompositeToSecond F G S)
      (firstCokernel_comp_second F G S)) :=
  CokernelCofork.IsColimit.ofπ (cokernelCompositeToSecond F G S) (firstCokernel_comp_second F G S)
    (fun k hk => descendSecondCokernel F G S k hk)
    (fun k hk => descendSecondCokernel_fac F G S k hk)
    (fun k hk m hm => descendSecondCokernel_unique F G S k hk m hm)

/-- The actual cokernel-stage sequence is exact at the composite cokernel defect. -/
lemma cokernelCompositionRow_exact : (cokernelCompositionRow F G S).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (cokernelCompositionIsCokernel F G S)

end CategoryTheory.ShortComplex.HomologyComparisonDefect
