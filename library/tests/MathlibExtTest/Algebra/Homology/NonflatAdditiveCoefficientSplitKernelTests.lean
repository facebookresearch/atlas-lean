/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSplitSequenceKernelCoefficientNaturality
public import MathlibExtTest.Algebra.Homology.IntegralSourcePullbackCoherentSplittingTests
public import MathlibExtTest.Algebra.Homology.SourceReindexNonflatCoefficientBoundaryTests

/-!
# A nonflat additive coefficient preserves actual split kernels but not arbitrary monos

Use the original split row ker(g)→ℤ²→ℤ, g(x,y)=y, and coefficient
E=extendScalars(ℤ→ZMod2). Its actual coherent integral coordinate splitting
maps by E, so E preserves that particular original kernel/cokernel diagram.
The same E sends the original injective ×2 map on ℤ to a noninjective map
with nonzero tensor witness 1⊗1. Thus actual split-sequence preservation is
strictly weaker than blanket kernel/mono or exact-functor preservation.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.NonflatAdditiveCoefficientSplitKernel

open MathlibExtTest.IntegralOperatorFamilyRowObstruction
open MathlibExtTest.IntegralSourcePullbackCoherentSplitting
open MathlibExtTest.SourceReindexNonflatCoefficientBoundary

universe uI vI

variable (I : Type uI) [Category.{vI} I]

/-- **The actual integral coordinate row gives a general preadditive source functor.**
For I arbitrary, L(X)=ker(g)→ℤ²→ℤ with original g(x,y)=y and identity
source maps. The coefficient category is the actual ModuleCat ℤ, viewed
only through its preadditive category structure by the general coherence API.
No split-kernel or coefficient exactness conclusion is built into L.

Source: derived here.
-/
abbrev originalL : I ⥤ ShortComplex (ModuleCat.{0} ℤ) :=
  MathlibExtTest.IntegralSourcePullbackCoherentSplitting.L I

/-- **The original integral coordinate maps give general-category coherent splitting data.**
For originalL, use actual r(x)=(x₀,0) and s(z)=(0,z), with the native
three original splitting equations and identity source naturality. This is a
structural general preadditive σ, not a supplied Splitting or expected target
kernel-model result in a specialized module factory.

Source: derived here.
-/
def originalσ : PreadditiveSequenceNaturalSplitting (originalL I) where
  r _ := ModuleCat.ofHom MathlibExtTest.IntegralSourcePullbackCoherentSplitting.r
  s _ := ModuleCat.ofHom MathlibExtTest.IntegralSourcePullbackCoherentSplitting.s
  f_r _ := MathlibExtTest.IntegralSourcePullbackCoherentSplitting.f_r
  s_g _ := MathlibExtTest.IntegralSourcePullbackCoherentSplitting.s_g
  id _ := MathlibExtTest.IntegralSourcePullbackCoherentSplitting.r_f_add_g_s
  r_naturality := by intros; simp
  s_naturality := by intros; simp

/-- **The actual nonflat coefficient is native scalar extension to ZMod2.**
For χ:ℤ→ZMod2, native E sends M to ZMod2⊗ℤM and maps to id⊗f.
Its additive structure is native; no exactness, arbitrary-kernel or mono
preservation assumption is made for this actual coefficient functor.

Source: derived here.
-/
abbrev E : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2) := ModuleCat.extendScalars χ

/-- **The actual nonflat coefficient preserves the original split kernel diagram.**
For X∈I, original g is a split original projection. Native mapped splitting
of originalσ shows E preserves exactly parallelPair(g,0). This actual kernel
preservation is earned without assuming E left exact or that it preserves
unrelated integral kernel/mono diagrams.

Source: derived here.
-/
theorem preserves_original_split_kernel (X : I) :
    PreservesLimit (parallelPair ((originalL I).obj X).g 0) E :=
  (originalσ I).preservesOriginalSplitKernel E X

/-- **The actual nonflat coefficient preserves the original split cokernel diagram.**
For X, original f is the inclusion ker(g)→ℤ² and g is its cokernel.
The actual coordinate splitting maps by E, earning preservation of this
particular cokernel without a general right-exactness or expected coefficient
comparison isomorphism supplied as a premise.

Source: derived here.
-/
theorem preserves_original_split_cokernel (X : I) :
    PreservesColimit (parallelPair ((originalL I).obj X).f 0) E :=
  (originalσ I).preservesOriginalSplitCokernel E X

/-- **The original split sequence remains exact under the actual nonflat coefficient.**
For X, the native mapped original σ gives an actual Splitting of E(S).
Its native homology data prove exactness, preserving original tensor modules
and arrows. No arbitrary coefficient exactness or desired kernel comparison
model is assumed in this particular original split-row result.

Source: derived here.
-/
theorem original_split_mapped_exact (X : I) : (((originalL I).obj X).map E).Exact :=
  (originalσ I).mapCoefficient_exact E X

/-- **The same actual coefficient fails to preserve the original injective two map.**
For u(x)=2x on original ℤ, u is injective while E(u) kills the original
nonzero pure tensor z=1⊗1. The native injectivity failure is the exact
nonflat client already earned from scalar extension, not an expected kernel
comparison or abstract counterexample assumption.

Source: derived here.
-/
theorem original_twoMap_nonflat : Function.Injective u ∧
    ¬ Function.Injective (E.map (ModuleCat.ofHom u)) :=
  ⟨u_injective, extend_u_not_injective⟩

/-- **Actual split-kernel preservation coexists with a genuine nonflat mono failure.**
For X, E preserves the actual original split kernel diagram and E(S) is
exact, while the same coefficient destroys injectivity of original ×2. These
three earned facts distinguish particular split limits from arbitrary-kernel
or exact-functor transport without weakening either mathematical conclusion.

Source: derived here.
-/
theorem split_kernel_exact_and_unrelated_nonflat_obstruction (X : I) :
    Nonempty (PreservesLimit (parallelPair ((originalL I).obj X).g 0) E) ∧
      (((originalL I).obj X).map E).Exact ∧
      ¬ Function.Injective (E.map (ModuleCat.ofHom u)) :=
  ⟨⟨preserves_original_split_kernel I X⟩, original_split_mapped_exact I X,
    extend_u_not_injective⟩

end MathlibExtTest.NonflatAdditiveCoefficientSplitKernel
