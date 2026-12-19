/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeRestrictedBasis
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Native integral coextension lifts actual epimorphisms

The actual restricted regular ring has a native rank-two projective basis.
An actual coextension element is an original map out of that module; native
factorThru lifts it through an original integer-module epimorphism. The native
carrier equivalence returns the original coextension preimage.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeCoextensionEpi

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeRestrictedBasis

/-- **The native integral coextension map has an actual preimage for every target element.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native restriction $F$ and
coextension $G$. For actual integer modules $X,Y$, original epi $g:X\to Y$,
and actual $x:G(Y)$, there is $y:G(X)$ with $G(g)(y)=x$.
The native carrier turns $x$ into $f:FP\to Y$. The proved native projectivity of
$FP$ and factorThru give $b:FP\to X$ with $b;g=f$, and the inverse carrier
equivalence gives the actual $y$. No target preimage or projectivity premise is assumed.

Source: derived here. -/
lemma native_coextension_map_surjective {X Y : ModuleCat.{0} ℤ}
    (g : X ⟶ Y) [Epi g] : Function.Surjective (G.map g) := by
  letI : Projective (F.obj P) := restrictedRegular_projective
  intro x
  let f : F.obj P ⟶ Y := ModuleCat.ofHom
    (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) Y x)
  let b := Projective.factorThru f g
  let y : G.obj X := (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) X).symm b.hom
  refine ⟨y, ?_⟩
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro r
  have h := congrArg (fun a : F.obj P ⟶ Y => a.hom r)
    (Projective.factorThru_comp f g)
  exact h

/-- **Actual native integral coextension preserves original epimorphisms.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and native coextension
$G:\operatorname{ModuleCat}^{0}(\mathbb Z)\to\operatorname{ModuleCat}^{0}(R)$.
For every original integer-module epi $g:X\to Y$, the actual $G(g)$ is epic.
The proved original carrier preimage construction gives surjectivity, and the
native module-category epi criterion gives the stated property.
No mapped projectivity, fullness or exactness outcome is supplied as a hypothesis.

Source: derived here. -/
lemma native_coextension_map_epi {X Y : ModuleCat.{0} ℤ} (g : X ⟶ Y) [Epi g] :
    Epi (G.map g) :=
  (ModuleCat.epi_iff_surjective (G.map g)).2 (native_coextension_map_surjective g)

end MathlibExtTest.IntegralDualNumberNativeCoextensionEpi
