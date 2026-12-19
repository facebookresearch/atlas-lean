/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionExactness

/-!
# Original coefficient squares act on the composition obstruction sequence

The two original factor squares earn the composite square and the five
native kernel/cokernel naturality laws. The positive obstruction retains
the original middle coefficient. An arbitrary functor preserving zero morphisms compares
that obstruction through native kernelComparison and cokernelComparison,
without assuming preservation of kernels or exact sequences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z X' Y' Z' : C}
  (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  (p : X ⟶ X') (q : Y ⟶ Y') (r : Z ⟶ Z')
  (hf : f ≫ q = p ≫ f') (hg : g ≫ r = q ≫ g')

include hf hg in
/-- **Original factor coefficients earn the actual composite square.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\),
\(f':X'\to Y'\), \(g':Y'\to Z'\), and coefficients \((p,q,r)\) satisfy
\(f;q=p;f'\) and \(g;r=q;g'\). Then \(f;g;r=p;f';g'\).
This square is derived from the two original squares, not an extra input.

Source: derived here.
-/
theorem normCompositeCoefficient_square : (f ≫ g) ≫ r = p ≫ (f' ≫ g') := by
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

/-- **The actual kernel inclusion is natural under original factor coefficients.**
For abelian \(C\), original factor maps \(f,g,f',g'\), coefficients \((p,q,r)\),
and the two original squares \(f;q=p;f'\), \(g;r=q;g'\),
\(i_{f,g};\ker(p,r)=\ker(p,q);i_{f',g'}\).
The composite kernel map uses the earned composite square.

Source: derived here.
-/
theorem normCompositeKernelInclusion_naturality :
    normCompositeKernelInclusion f g ≫ kernel.map (f ≫ g) (f' ≫ g') p r
        (normCompositeCoefficient_square f g f' g' p q r hf hg) =
      kernel.map f f' p q hf ≫ normCompositeKernelInclusion f' g' := by
  apply (cancel_mono (kernel.ι (f' ≫ g'))).mp
  simp only [normCompositeKernelInclusion, kernel.map, Category.assoc,
    kernel.lift_ι_assoc, kernel.lift_ι, Category.comp_id, Category.id_comp]

/-- **The actual factor map between kernels is natural.**
For abelian \(C\), original maps \(f,g,f',g'\), coefficients \((p,q,r)\), and
the two factor squares, \(k_{f,g};\ker(q,r)=\ker(p,r);k_{f',g'}\).
The original first-factor square gives the remaining equality after
the native target-kernel inclusion is cancelled.

Source: derived here.
-/
theorem normCompositeKernelMap_naturality :
    normCompositeKernelMap f g ≫ kernel.map g g' q r hg =
      kernel.map (f ≫ g) (f' ≫ g') p r
          (normCompositeCoefficient_square f g f' g' p q r hf hg) ≫
        normCompositeKernelMap f' g' := by
  apply (cancel_mono (kernel.ι g')).mp
  simp only [normCompositeKernelMap, kernel.map, Category.assoc,
    kernel.lift_ι_assoc, kernel.lift_ι, Category.comp_id]
  exact congrArg (fun a => kernel.ι (f ≫ g) ≫ a) hf

/-- **The positive composition obstruction is natural in the actual middle coefficient.**
For abelian \(C\), \(f,g,f',g'\), coefficients \((p,q,r)\), and the two
original factor squares, \(\ker(q,r);\partial_{f',g'}=
\partial_{f,g};\operatorname{coker}(p,q)\).
Both sides retain the original middle map \(q\); no obstruction square is assumed.

Source: derived here.
-/
theorem normCompositeBoundary_naturality :
    kernel.map g g' q r hg ≫ normCompositeBoundary f' g' =
      normCompositeBoundary f g ≫ cokernel.map f f' p q hf := by
  calc
    kernel.map g g' q r hg ≫ normCompositeBoundary f' g' =
        (kernel.map g g' q r hg ≫ kernel.ι g') ≫ cokernel.π f' := by
          simp only [normCompositeBoundary, Category.assoc]
    _ = (kernel.ι g ≫ q) ≫ cokernel.π f' := by rw [kernel.map, kernel.lift_ι]
    _ = kernel.ι g ≫ (q ≫ cokernel.π f') := by rw [Category.assoc]
    _ = kernel.ι g ≫ (cokernel.π f ≫ cokernel.map f f' p q hf) := by
      rw [cokernel.map, cokernel.π_desc]
    _ = normCompositeBoundary f g ≫ cokernel.map f f' p q hf := by
      simp only [normCompositeBoundary, Category.assoc]

/-- **The actual factor map between cokernels is natural.**
For abelian \(C\), \(f,g,f',g'\), coefficients \((p,q,r)\), and the two
original factor squares, \(\operatorname{coker}(p,q);c_{f',g'}=
c_{f,g};\operatorname{coker}(p,r)\).
The second-factor square, followed by the native composite quotient,
proves the equality after cancelling the original epic projection.

Source: derived here.
-/
theorem normCompositeCokernelMap_naturality :
    cokernel.map f f' p q hf ≫ normCompositeCokernelMap f' g' =
      normCompositeCokernelMap f g ≫ cokernel.map (f ≫ g) (f' ≫ g') p r
        (normCompositeCoefficient_square f g f' g' p q r hf hg) := by
  apply (cancel_epi (cokernel.π f)).mp
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    cokernel.π_desc, normCompositeCokernelMap_projection]
  simpa only [Category.assoc] using
    congrArg (fun a => a ≫ cokernel.π (f' ≫ g')) hg.symm

/-- **The actual composite-cokernel projection is natural.**
For abelian \(C\), \(f,g,f',g'\), coefficients \((p,q,r)\), and the two
original factor squares, \(\operatorname{coker}(p,r);p_{f',g'}=
p_{f,g};\operatorname{coker}(q,r)\). Both sides retain the original
last coefficient \(r\) under the native quotient characteristics.

Source: derived here.
-/
theorem normCompositeCokernelProjection_naturality :
    cokernel.map (f ≫ g) (f' ≫ g') p r
        (normCompositeCoefficient_square f g f' g' p q r hf hg) ≫
      normCompositeCokernelProjection f' g' =
    normCompositeCokernelProjection f g ≫ cokernel.map g g' q r hg := by
  apply (cancel_epi (cokernel.π (f ≫ g))).mp
  simp only [normCompositeCokernelProjection, Category.assoc, cokernel.map,
    cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp]

section Functor

variable {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **A functor preserving zero morphisms retains the actual composition obstruction.**
Let \(C,D\) be abelian with independent universes, \(F:C\to D\) preserving zero morphisms,
and \(f:X\to Y\), \(g:Y\to Z\) arbitrary. With the native comparison maps
\(\kappa_g:F(\ker g)\to\ker(Fg)\) and
\(\chi_f:\operatorname{coker}(Ff)\to F(\operatorname{coker}f)\),
\(\kappa_g;\partial_{Ff,Fg};\chi_f=F(\partial_{f,g})\).
No preservation of kernels, cokernels or exact sequences is assumed.

Source: derived here.
-/
theorem normCompositeBoundary_functor_comparison :
    kernelComparison g F ≫ normCompositeBoundary (F.map f) (F.map g) ≫
        cokernelComparison f F = F.map (normCompositeBoundary f g) := by
  calc
    kernelComparison g F ≫ normCompositeBoundary (F.map f) (F.map g) ≫
        cokernelComparison f F =
      (kernelComparison g F ≫ kernel.ι (F.map g)) ≫
        (cokernel.π (F.map f) ≫ cokernelComparison f F) := by
          simp only [normCompositeBoundary, Category.assoc]
    _ = F.map (kernel.ι g) ≫ F.map (cokernel.π f) := by
      rw [kernelComparison_comp_ι, π_comp_cokernelComparison]
    _ = F.map (normCompositeBoundary f g) := by
      rw [normCompositeBoundary, F.map_comp]

/-- **Individual cokernel preservation gives the forward obstruction comparison.**
For abelian \(C,D\), zero-morphism-preserving \(F:C\to D\), and \(f:X\to Y\), \(g:Y\to Z\),
assume only that \(F\) preserves the parallel-pair colimit \((f,0)\).
Then \(\kappa_g;\partial_{Ff,Fg}=F(\partial_{f,g});q_f\), where
\(q_f:F(\operatorname{coker}f)\cong\operatorname{coker}(Ff)\) is the native
preserved-cokernel isomorphism. No kernel-preservation premise is needed.

Source: derived here.
-/
theorem normCompositeBoundary_functor_triangle
    [PreservesColimit (parallelPair f 0) F] :
    kernelComparison g F ≫ normCompositeBoundary (F.map f) (F.map g) =
      F.map (normCompositeBoundary f g) ≫ (PreservesCokernel.iso F f).hom := by
  apply (cancel_mono (cokernelComparison f F)).mp
  calc
    (kernelComparison g F ≫ normCompositeBoundary (F.map f) (F.map g)) ≫
        cokernelComparison f F = F.map (normCompositeBoundary f g) := by
          simpa only [Category.assoc] using normCompositeBoundary_functor_comparison f g F
    _ = (F.map (normCompositeBoundary f g) ≫ (PreservesCokernel.iso F f).hom) ≫
        cokernelComparison f F := by
          rw [← PreservesCokernel.iso_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Functor

end CategoryTheory.Abelian
