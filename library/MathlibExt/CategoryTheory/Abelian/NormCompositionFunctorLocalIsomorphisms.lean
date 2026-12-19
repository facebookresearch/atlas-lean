/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionFunctorRows

/-!
# Individual preservation gives actual comparison-row isomorphisms

The actual composite kernel and cokernel comparisons become isomorphisms
under preservation of their individual parallel-pair limit or colimit.
Preservation of the three particular row objects then gives native
short-complex isomorphisms, with the already constructed comparison maps.
No finite-exact functor or intended row isomorphism is a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Abelian

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **Individual composite-kernel preservation makes its actual comparison invertible.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms, and
\(f:X\to Y\), \(g:Y\to Z\) be arbitrary. Assume only preservation of
the limit of \((fg,0)\). Then
\[\kappa_{fg}:F(\ker(fg))\to\ker(F(f)F(g))\]
is an isomorphism. The native preserved-kernel isomorphism and the actual
identity square \(F(fg)=F(f)F(g)\) earn the two factors.

Source: derived here.
-/
theorem normCompositeKernelFunctorComparison_isIso
    [PreservesLimit (parallelPair (f ≫ g) 0) F] :
    IsIso (normCompositeKernelFunctorComparison F f g) := by
  haveI : IsIso (kernelComparison (f ≫ g) F) := by
    rw [← PreservesKernel.iso_hom]
    infer_instance
  unfold normCompositeKernelFunctorComparison
  infer_instance

/-- **Individual composite-cokernel preservation makes its actual comparison invertible.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and arbitrary
\(f:X\to Y\), \(g:Y\to Z\), assume preservation of the colimit of
\((fg,0)\). The actual map
\[\chi_{fg}:\operatorname{coker}(F(f)F(g))\to F(\operatorname{coker}(fg))\]
is an isomorphism. Both its native quotient factors are earned from this
individual preservation and the actual functor-composition equation.

Source: derived here.
-/
theorem normCompositeCokernelFunctorComparison_isIso
    [PreservesColimit (parallelPair (f ≫ g) 0) F] :
    IsIso (normCompositeCokernelFunctorComparison F f g) := by
  haveI : IsIso (cokernelComparison (f ≫ g) F) := by
    rw [← PreservesCokernel.iso_inv]
    infer_instance
  unfold normCompositeCokernelFunctorComparison
  infer_instance

/-- **The three individual kernels give the actual kernel-row comparison isomorphism.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms,
\(f:X\to Y\), \(g:Y\to Z\), and assume preservation of the three limits
\((f,0),(fg,0),(g,0)\). The constructed comparison
\[F[\ker f\to\ker(fg)\to\ker g]
 \longrightarrow[\ker F(f)\to\ker(F(f)F(g))\to\ker F(g)]\]
is an isomorphism. The native short-complex criterion uses the three
actual component comparisons, without a global finite-limit hypothesis.

Source: derived here.
-/
theorem normCompositeKernelRowFunctorComparison_isIso
    [PreservesLimit (parallelPair f 0) F]
    [PreservesLimit (parallelPair (f ≫ g) 0) F]
    [PreservesLimit (parallelPair g 0) F] :
    IsIso (normCompositeKernelRowFunctorComparison F f g) := by
  apply (ShortComplex.isIso_iff _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change IsIso (kernelComparison f F)
    rw [← PreservesKernel.iso_hom]
    infer_instance
  · change IsIso (normCompositeKernelFunctorComparison F f g)
    exact normCompositeKernelFunctorComparison_isIso F f g
  · change IsIso (kernelComparison g F)
    rw [← PreservesKernel.iso_hom]
    infer_instance

/-- **The three individual cokernels give the actual backward quotient-row isomorphism.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and arbitrary
\(f:X\to Y\), \(g:Y\to Z\), assume preservation of the three colimits
\((f,0),(fg,0),(g,0)\). The constructed comparison
\[[\operatorname{coker}F(f)\to\operatorname{coker}(F(f)F(g))\to\operatorname{coker}F(g)]
 \longrightarrow F[\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g]\]
is an isomorphism of short complexes. Its direction and original quotient
characteristics are retained by the native component isomorphisms.

Source: derived here.
-/
theorem normCompositeCokernelRowFunctorComparison_isIso
    [PreservesColimit (parallelPair f 0) F]
    [PreservesColimit (parallelPair (f ≫ g) 0) F]
    [PreservesColimit (parallelPair g 0) F] :
    IsIso (normCompositeCokernelRowFunctorComparison F f g) := by
  apply (ShortComplex.isIso_iff _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change IsIso (cokernelComparison f F)
    rw [← PreservesCokernel.iso_inv]
    infer_instance
  · change IsIso (normCompositeCokernelFunctorComparison F f g)
    exact normCompositeCokernelFunctorComparison_isIso F f g
  · change IsIso (cokernelComparison g F)
    rw [← PreservesCokernel.iso_inv]
    infer_instance

/-- **Two individual kernels and the first cokernel give the actual obstruction-row iso.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms,
\(f:X\to Y\), \(g:Y\to Z\), and assume preservation of the limits
\((fg,0),(g,0)\) and the colimit \((f,0)\). The actual map
\[F[\ker(fg)\to\ker g\to\operatorname{coker}f]
 \longrightarrow[\ker(F(f)F(g))\to\ker F(g)\to\operatorname{coker}F(f)]\]
is an isomorphism. The positive connecting square is the already constructed
individual-cokernel triangle, rather than an expected-square premise.

Source: derived here.
-/
theorem normCompositeFirstObstructionFunctorComparison_isIso
    [PreservesLimit (parallelPair (f ≫ g) 0) F]
    [PreservesLimit (parallelPair g 0) F]
    [PreservesColimit (parallelPair f 0) F] :
    IsIso (normCompositeFirstObstructionFunctorComparison F f g) := by
  apply (ShortComplex.isIso_iff _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change IsIso (normCompositeKernelFunctorComparison F f g)
    exact normCompositeKernelFunctorComparison_isIso F f g
  · change IsIso (kernelComparison g F)
    rw [← PreservesKernel.iso_hom]
    infer_instance
  · change IsIso (PreservesCokernel.iso F f).hom
    infer_instance

/-- **The three actual kernel preservations construct the native comparison-row iso.**
In abelian \(C,D\), let \(F:C\to D\) preserve zero morphisms and the
limits \((f,0),(fg,0),(g,0)\) for \(f:X\to Y\), \(g:Y\to Z\).
The resulting isomorphism
\[F[\ker f\to\ker(fg)\to\ker g]
 \simeq[\ker F(f)\to\ker(F(f)F(g))\to\ker F(g)]\]
has the actual forward kernel comparison as its hom. This uses the existing
native isomorphism constructor after the earned component proof.

Source: derived here.
-/
def normCompositeKernelRowFunctorIso
    [PreservesLimit (parallelPair f 0) F]
    [PreservesLimit (parallelPair (f ≫ g) 0) F]
    [PreservesLimit (parallelPair g 0) F] :
    (normCompositeKernelRow f g).map F ≅ normCompositeKernelRow (F.map f) (F.map g) := by
  letI := normCompositeKernelRowFunctorComparison_isIso F f g
  exact asIso (normCompositeKernelRowFunctorComparison F f g)

/-- **The three actual cokernel preservations construct the native backward row iso.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and original
\(f:X\to Y\), \(g:Y\to Z\), preservation of \((f,0),(fg,0),(g,0)\)
as colimits gives
\[[\operatorname{coker}F(f)\to\operatorname{coker}(F(f)F(g))\to\operatorname{coker}F(g)]
 \simeq F[\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g].\]
The hom is the actual backward quotient comparison, with its original projection equations.

Source: derived here.
-/
def normCompositeCokernelRowFunctorIso
    [PreservesColimit (parallelPair f 0) F]
    [PreservesColimit (parallelPair (f ≫ g) 0) F]
    [PreservesColimit (parallelPair g 0) F] :
    normCompositeCokernelRow (F.map f) (F.map g) ≅ (normCompositeCokernelRow f g).map F := by
  letI := normCompositeCokernelRowFunctorComparison_isIso F f g
  exact asIso (normCompositeCokernelRowFunctorComparison F f g)

/-- **The actual mixed kernel/cokernel inputs construct the first obstruction-row iso.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms,
\(f:X\to Y\), \(g:Y\to Z\), the limits \((fg,0),(g,0)\), and the
colimit \((f,0)\). The resulting native isomorphism
\[F[\ker(fg)\to\ker g\to\operatorname{coker}f]
 \simeq[\ker(F(f)F(g))\to\ker F(g)\to\operatorname{coker}F(f)]\]
has the actual forward obstruction comparison as hom. Every needed input
is an individual original parallel pair, with no intended model Iso assumed.

Source: derived here.
-/
def normCompositeFirstObstructionFunctorIso
    [PreservesLimit (parallelPair (f ≫ g) 0) F]
    [PreservesLimit (parallelPair g 0) F]
    [PreservesColimit (parallelPair f 0) F] :
    (normCompositeFirstObstructionRow f g).map F ≅
      normCompositeFirstObstructionRow (F.map f) (F.map g) := by
  letI := normCompositeFirstObstructionFunctorComparison_isIso F f g
  exact asIso (normCompositeFirstObstructionFunctorComparison F f g)

end CategoryTheory.Abelian
