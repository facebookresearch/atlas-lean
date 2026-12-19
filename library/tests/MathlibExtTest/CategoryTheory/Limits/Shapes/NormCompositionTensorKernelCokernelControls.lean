/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionFunctorLocalIsomorphisms
public import MathlibExtTest.CategoryTheory.Limits.Shapes.NormCompositionSharpIntegerAndModSixRows
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialChosenLimitNormComposition
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Actual tensor functor: invertible quotient comparison and missing kernel coefficient

Tensoring over the integers with ZMod6 is the native tensor-left functor.
Its monoidal-closed adjunction supplies colimit preservation, so the actual
composition cokernel-row comparison is an isomorphism. The injective integer
double has zero source kernel, while its tensor image has the actual nonzero
coefficient 3⊗1. The kernel comparison is zero and not epic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.MonoidalCategory
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement
open scoped MonoidalCategory TensorProduct

namespace MathlibExtTest.NormCompositionTensorKernelCokernelControls

open NormCompositionModSixAndIntegerControls
open NormCompositionSharpIntegerAndModSixRows

/-- **The original integral module of zero-divisor coefficients.**
Let \(R=\mathbb Z/6\). Define \(N=R\) as an actual object of
\(\mathrm{ModuleCat}(\mathbb Z)\), using the native integer module structure.

Source: derived here.
-/
abbrev N := ModuleCat.of ℤ R

/-- **The actual native coefficient functor tensors with ZMod6.**
For \(N=\mathbb Z/6\) as an integer module, let
\[T=N\otimes_{\mathbb Z}(-):\mathrm{ModuleCat}(\mathbb Z)
 \longrightarrow\mathrm{ModuleCat}(\mathbb Z).\]
This is the existing monoidal tensor-left functor, retaining its native
tensor objects and maps. No kernel-preservation property is assumed.

Source: derived here.
-/
def tensorSix : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorLeft N

/-- **The actual tensor coefficient functor is additive.**
For the native integer-module functor \(T=N\otimes(-)\),
the native monoidal-preadditive instance gives additivity and hence
preservation of zero morphisms. This instance is visible before comparison types.

Source: derived here.
-/
instance tensorSix_additive : tensorSix.Additive := by
  unfold tensorSix
  infer_instance

/-- **The native tensor adjunction earns colimit preservation.**
For \(N=\mathbb Z/6\) and \(T=N\otimes_{\mathbb Z}(-)\),
the native monoidal-closed adjunction \(N\otimes(-)\dashv\operatorname{Hom}(N,-)\)
gives preservation of colimits. No exactness or flatness is a hypothesis.

Source: derived here.
-/
instance tensorSix_preservesColimits : PreservesColimits tensorSix := by
  unfold tensorSix
  infer_instance

/-- **The original integer double is the actual two-term identity norm.**
For \(L=\mathbb Z\), \(a(n)=2n\), and every \(d\in\mathbb N\),
\[N_d^2(1_L)=a.\]
The finite identity-norm formula and the original integer scalar structure
prove the equality, so the subsequent comparisons concern actual norm factors.

Source: derived here.
-/
theorem integerDouble_identity_norm (d : ℕ) : normMap (𝟙 L) d 2 = integerDouble := by
  rw [normMap_identity]
  ext x
  change (2 : ℕ) • x = (2 : ℤ) * x
  rw [two_nsmul, two_mul]

/-- **The actual tensor image of the double remains the two-term identity norm.**
For \(L=\mathbb Z\), \(a(n)=2n\), \(T=(\mathbb Z/6)\otimes(-)\),
and every \(d\in\mathbb N\),
\[T(a)=N_d^2(1_{T(L)}).\]
Native additivity preserves the actual finite sum and the functor preserves
identity. The norm formula survives despite the kernel-comparison failure below.

Source: derived here.
-/
theorem tensorMappedDouble_identity_norm (d : ℕ) :
    tensorSix.map integerDouble = normMap (𝟙 (tensorSix.obj L)) d 2 := by
  rw [← integerDouble_identity_norm d, map_normMap, Functor.map_id]

/-- **The original coefficient 3 gives an actual tensor-valued integer map.**
Let \(L=\mathbb Z\), \(N=\mathbb Z/6\), and \(T=N\otimes(-)\).
The native bilinear map constructs
\[b:L\to T(L),\qquad b(n)=3\otimes n.\]
At \(1\), this is the same nonzero tensor coefficient used by the scalar norm control.

Source: derived here.
-/
def tensorPointMap : L ⟶ tensorSix.obj L :=
  ModuleCat.ofHom (TensorProduct.mk ℤ R ℤ (3 : R))

/-- **The actual tensor coefficient map is annihilated by the mapped integer double.**
For \(L=\mathbb Z\), \(a(n)=2n\), \(T=(\mathbb Z/6)\otimes(-)\),
and \(b(n)=3\otimes n\),
\[b;T(a)=0.\]
The native tensor map gives \(3\otimes2n=(2\cdot3)\otimes n=0\),
with the original zero-divisor coefficient retained.

Source: derived here.
-/
theorem tensorPointMap_condition : tensorPointMap ≫ tensorSix.map integerDouble = 0 := by
  ext x
  change (N ◁ integerDouble) ((3 : R) ⊗ₜ[ℤ] x) = 0
  rw [← id_tensorHom, ModuleCat.tensorHom_tmul]
  change (3 : R) ⊗ₜ[ℤ] ((2 : ℤ) • x) = 0
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    show (2 : ℤ) • (3 : R) = 0 from by decide, TensorProduct.zero_tmul]

/-- **The actual missing coefficient lifts to the native mapped kernel.**
Let \(L=\mathbb Z\), \(N=\mathbb Z/6\), \(T=N\otimes_{\mathbb Z}(-)\),
\(a(n)=2n\), and \(b(n)=3\otimes n\). The proved annihilation gives the native lift
\[u:L\to\ker T(a),\qquad u;\iota_{T(a)}=b.\]
The kernel and map are actual native objects; no kernel model or desired lift is assumed.

Source: derived here.
-/
def tensorKernelPoint : L ⟶ kernel (tensorSix.map integerDouble) :=
  kernel.lift (tensorSix.map integerDouble) tensorPointMap tensorPointMap_condition

/-- **The native mapped-kernel lift retains the original tensor coefficient.**
For \(L=\mathbb Z\), \(T=(\mathbb Z/6)\otimes(-)\), \(a(n)=2n\),
and \(u:L\to\ker T(a)\), the native characteristic is
\[u;\iota_{T(a)}=b,\qquad b(n)=3\otimes n.\]

Source: derived here.
-/
theorem tensorKernelPoint_inclusion :
    tensorKernelPoint ≫ kernel.ι (tensorSix.map integerDouble) = tensorPointMap := by
  rw [tensorKernelPoint, kernel.lift_ι]

/-- **The actual tensor coefficient map is nonzero.**
For \(T=(\mathbb Z/6)\otimes(-)\) and \(b:\mathbb Z\to T(\mathbb Z)\),
\[b\ne0.\]
Evaluation at \(1\) gives the actual nonzero tensor \(3\otimes1\).

Source: derived here.
-/
theorem tensorPointMap_nonzero : tensorPointMap ≠ 0 := by
  intro h
  have hh := ConcreteCategory.congr_hom h (1 : ℤ)
  change (3 : R) ⊗ₜ[ℤ] (1 : ℤ) = 0 at hh
  exact triple_tensor_nonzero hh

/-- **The actual native mapped kernel has a nonzero coefficient lift.**
For the original integer double \(a\) and \(T=(\mathbb Z/6)\otimes(-)\),
\[u:\mathbb Z\to\ker T(a)\quad\text{is nonzero}.\]
Its composite with the native kernel inclusion is the proved nonzero map
\(n\mapsto3\otimes n\).

Source: derived here.
-/
theorem tensorKernelPoint_nonzero : tensorKernelPoint ≠ 0 := by
  intro h
  apply tensorPointMap_nonzero
  rw [← tensorKernelPoint_inclusion, h, zero_comp]

/-- **The actual original integer-double kernel inclusion is zero.**
Let \(a:\mathbb Z\to\mathbb Z\), \(a(n)=2n\). Then
\[\iota_a:\ker a\to\mathbb Z\quad\text{is zero}.\]
The original injectivity gives monicity, and native cancellation of
\(\iota_a;a=0\) gives the conclusion.

Source: derived here.
-/
theorem integerKernelInclusion_zero : kernel.ι integerDouble = 0 := by
  letI : Mono integerDouble := integerDouble_mono
  apply (cancel_mono integerDouble).mp
  rw [kernel.condition, zero_comp]

/-- **The actual tensor kernel comparison for the integer double is zero.**
For \(a(n)=2n\) on \(L=\mathbb Z\) and \(T=(\mathbb Z/6)\otimes(-)\),
\[\kappa_a=0:T(\ker a)\longrightarrow\ker T(a).\]
The original kernel inclusion is zero and the functor preserves zero morphisms;
native target-kernel cancellation proves the comparison is zero.

Source: derived here.
-/
theorem tensorKernelComparison_zero : kernelComparison integerDouble tensorSix = 0 := by
  apply (cancel_mono (kernel.ι (tensorSix.map integerDouble))).mp
  rw [kernelComparison_comp_ι, integerKernelInclusion_zero, Functor.map_zero, zero_comp]

/-- **The actual tensor kernel comparison misses a nonzero original coefficient.**
With \(L=\mathbb Z\), \(a(n)=2n\), and \(T=(\mathbb Z/6)\otimes(-)\),
\[\kappa_a:T(\ker a)\to\ker T(a)\quad\text{is not epic}.\]
Epicity would force the native target inclusion to be zero. The actual lift
\(u\) would then kill the nonzero coefficient \(3\otimes1\), a contradiction.

Source: derived here.
-/
theorem tensorKernelComparison_not_epi : ¬ Epi (kernelComparison integerDouble tensorSix) := by
  intro h
  letI : Epi (kernelComparison integerDouble tensorSix) := h
  have hi : kernel.ι (tensorSix.map integerDouble) = 0 := by
    apply (cancel_epi (kernelComparison integerDouble tensorSix)).mp
    rw [kernelComparison_comp_ι, integerKernelInclusion_zero, Functor.map_zero, comp_zero]
  apply tensorPointMap_nonzero
  rw [← tensorKernelPoint_inclusion, hi, comp_zero]

/-- **The actual tensor composition kernel-row comparison is not an isomorphism.**
For the integer double \(a\) and \(T=(\mathbb Z/6)\otimes(-)\), the actual map
\[T[\ker a\to\ker(aa)\to\ker a]
 \longrightarrow[\ker T(a)\to\ker(T(a)T(a))\to\ker T(a)]\]
is not an isomorphism. Its first component is the proved nonepic native kernel comparison.

Source: derived here.
-/
theorem tensorKernelRowComparison_not_isIso :
    ¬ IsIso (normCompositeKernelRowFunctorComparison tensorSix integerDouble integerDouble) := by
  intro h
  have hi := ((ShortComplex.isIso_iff _).mp h).1
  change IsIso (kernelComparison integerDouble tensorSix) at hi
  letI : IsIso (kernelComparison integerDouble tensorSix) := hi
  exact tensorKernelComparison_not_epi inferInstance

/-- **The actual tensor composition quotient-row comparison is an isomorphism.**
For \(a(n)=2n\) and \(T=(\mathbb Z/6)\otimes(-)\), the actual backward map
\[[\operatorname{coker}T(a)\to\operatorname{coker}(T(a)T(a))\to\operatorname{coker}T(a)]
 \longrightarrow T[\operatorname{coker}a\to\operatorname{coker}(aa)\to\operatorname{coker}a]\]
is an isomorphism. The native tensor adjunction supplies preservation of
the three individual quotient colimits, despite the actual kernel-comparison failure.

Source: derived here.
-/
theorem tensorCokernelRowComparison_isIso :
    IsIso (normCompositeCokernelRowFunctorComparison tensorSix integerDouble integerDouble) :=
  normCompositeCokernelRowFunctorComparison_isIso tensorSix integerDouble integerDouble

/-- **The actual tensor quotient-row model is the constructed native isomorphism.**
For the integer double \(a\) and \(T=(\mathbb Z/6)\otimes(-)\),
\[[\operatorname{coker}T(a)\to\operatorname{coker}(T(a)T(a))\to\operatorname{coker}T(a)]
 \simeq T[\operatorname{coker}a\to\operatorname{coker}(aa)\to\operatorname{coker}a].\]
Its hom is the actual backward quotient comparison, with no assumed result Iso.

Source: derived here.
-/
def tensorCokernelRowIso :
    normCompositeCokernelRow (tensorSix.map integerDouble) (tensorSix.map integerDouble) ≅
      (normCompositeCokernelRow integerDouble integerDouble).map tensorSix :=
  normCompositeCokernelRowFunctorIso tensorSix integerDouble integerDouble

end MathlibExtTest.NormCompositionTensorKernelCokernelControls
