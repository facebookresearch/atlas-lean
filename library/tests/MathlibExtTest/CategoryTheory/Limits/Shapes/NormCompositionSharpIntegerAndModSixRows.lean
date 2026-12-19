/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionSharpOuterRows
public import MathlibExtTest.CategoryTheory.Limits.Shapes.NormCompositionModSixAndIntegerControls

/-!
# The actual scalar-two outer rows over integers and ZMod6

The injective integer double map gives a native short-exact cokernel row.
Over ZMod6 the actual scalar-two norms have a nonzero positive boundary,
so neither outer row is short exact and the induced cokernel map is not
monic. These use the same scalar and native composition maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.NormCompositionSharpIntegerAndModSixRows

open NormCompositionModSixAndIntegerControls

/-- **The original rank-one integral coefficient module.**
Let \(L=\mathbb Z\) as an actual object of \(\mathrm{ModuleCat}(\mathbb Z)\).

Source: derived here.
-/
abbrev L := ModuleCat.of ℤ ℤ

/-- **The actual integral scalar-two factor.**
On the original module \(L=\mathbb Z\), define \(a_{\mathbb Z}(n)=2n\).
This is the native module-category morphism of the original integer double linear map.

Source: derived here.
-/
def integerDouble : L ⟶ L :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **The original integer scalar-two factor is monic.**
For \(L=\mathbb Z\) and \(a_{\mathbb Z}(n)=2n\), the native module-category
monicity criterion reads the proved injectivity of the actual integer map.
No coefficient-functor exactness or resulting row property is assumed.

Source: derived here.
-/
theorem integerDouble_mono : Mono integerDouble :=
  (ModuleCat.mono_iff_injective integerDouble).mpr integer_double_injective

/-- **The actual integral two-factor cokernel row is short exact.**
For the original integer double \(a_{\mathbb Z}:L\to L\),
\[0\to\operatorname{coker}a_{\mathbb Z}
 \to\operatorname{coker}(a_{\mathbb Z}a_{\mathbb Z})
 \to\operatorname{coker}a_{\mathbb Z}\to0\]
is the native short-exact row with its actual induced factor and projection maps.
The original second factor is monic, which earns the zero connecting obstruction.

Source: derived here.
-/
theorem integerDouble_cokernelRow_shortExact :
    (normCompositeCokernelRow integerDouble integerDouble).ShortExact := by
  letI : Mono integerDouble := integerDouble_mono
  exact (normCompositeOuterRows_shortExact_of_mono_second integerDouble integerDouble).2

/-- **The actual integral positive composition boundary is zero.**
For \(L=\mathbb Z\) and the actual double map \(a_{\mathbb Z}\),
\[\partial_{a_{\mathbb Z},a_{\mathbb Z}}=0.\]
The original monicity gives this conclusion through the native kernel inclusion,
without assuming a zero boundary or a short-exact model in advance.

Source: derived here.
-/
theorem integerDouble_boundary_zero : normCompositeBoundary integerDouble integerDouble = 0 := by
  letI : Mono integerDouble := integerDouble_mono
  exact normCompositeBoundary_zero_of_mono_second integerDouble integerDouble

/-- **The actual ZMod6 scalar-two cokernel factor is not monic.**
Let \(R=\mathbb Z/6\), \(M=R\), and \(a(x)=2x\). For the actual induced map
\[c_{a,a}:\operatorname{coker}a\to\operatorname{coker}(aa),\]
monicity would force the original positive boundary to be zero. Its actual
kernel coefficient 3 gives the proved nonzero boundary, so \(c_{a,a}\) is not monic.

Source: derived here.
-/
theorem modSix_cokernelMap_not_mono : ¬ Mono (normCompositeCokernelMap double double) := by
  intro h
  exact double_boundary_nonzero ((normCompositeCokernelMap_mono_iff_boundary_zero
    double double).mp h)

/-- **Neither actual ZMod6 outer norm row is short exact.**
For \(R=\mathbb Z/6\), the original scalar-two norm \(a\), and its actual
composite \(aa=N_1^4(1_M)\), both assertions fail:
\[[\ker a\to\ker(aa)\to\ker a]\text{ is short exact},\qquad
 [\operatorname{coker}a\to\operatorname{coker}(aa)\to\operatorname{coker}a]
 \text{ is short exact}.\]
The sharp native criteria detect the same proved boundary represented by 3.
The four original adjacent rows remain exact; this theorem concerns their outer endpoints.

Source: derived here.
-/
theorem modSix_outerRows_not_shortExact :
    ¬ (normCompositeKernelRow double double).ShortExact ∧
      ¬ (normCompositeCokernelRow double double).ShortExact := by
  constructor
  · intro h
    exact double_boundary_nonzero ((normCompositeKernelRow_shortExact_iff double double).mp h)
  · intro h
    exact double_boundary_nonzero ((normCompositeCokernelRow_shortExact_iff double double).mp h)

end MathlibExtTest.NormCompositionSharpIntegerAndModSixRows
