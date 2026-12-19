/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeCoextensionEpi
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The actual integral coextension sends original short exact sequences to short exact sequences

The native right adjunction preserves the original kernel and earns additivity.
The actual rank-two projective ring module lifts every original epimorphism.
These two earned properties give the mapped short exact sequence, without an
assumed exactness outcome or arbitrary mapped projectivity.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeCoextensionShortExact

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeRestrictedBasis
open MathlibExtTest.IntegralDualNumberNativeCoextensionEpi

private instance : F.Additive := by infer_instance
private instance : G.Additive := nativeAdjunction.right_adjoint_additive
private instance : PreservesFiniteLimits G := by
  letI : PreservesLimits G := nativeAdjunction.rightAdjoint_preservesLimits
  infer_instance

/-- **The actual native integral coextension preserves an original short exact sequence.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native integer restriction/coextension
$F\dashv G$, and an actual short exact integer-module sequence
$S=(X_1\to^iX_2\to^pX_3)$ with witness $h_S$.
Then the actual original mapped sequence $G(S)$ is short exact.
The native right adjunction preserves the kernel, so original exactness and
monicity are retained. The proved rank-two lift through the actual epi $p$
supplies epimorphy of $G(p)$. No exactness of $G$ is an input premise.

Source: derived here. -/
lemma native_coextension_map_shortExact {S : ShortComplex (ModuleCat.{0} ℤ)}
    (hS : S.ShortExact) : (S.map G).ShortExact := by
  letI : Projective (F.obj P) := restrictedRegular_projective
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  letI : Epi (G.map S.g) := native_coextension_map_epi S.g
  refine ShortComplex.ShortExact.mk' ?_ (by infer_instance) (by infer_instance)
  apply (ShortComplex.moduleCat_exact_iff (S.map G)).2
  intro x hx
  let f : F.obj P ⟶ S.X₂ := ModuleCat.ofHom
    (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) S.X₂ x)
  have hf : f ≫ S.g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have h := congrArg (fun z : G.obj S.X₃ => z r) hx
    exact h
  let b := hS.exact.liftFromProjective f hf
  have hb : b ≫ S.f = f := hS.exact.liftFromProjective_comp f hf
  let y : G.obj S.X₁ := (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) S.X₁).symm b.hom
  refine ⟨y, ?_⟩
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro r
  have h := congrArg (fun a : F.obj P ⟶ S.X₂ => a.hom r) hb
  exact h

/-- **The actual native integral coextension lifts a zero-composite original middle element.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native $G$, actual short exact
$S=(X_1\to^iX_2\to^pX_3)$ and original $x:G(X_2)$ with $G(p)(x)=0$.
There is actual $y:G(X_1)$ with $G(i)(y)=x$.
The proved native mapped short exactness and original module-category exactness
criterion supply the actual element. No expected kernel lift is assumed.

Source: derived here. -/
lemma native_coextension_middle_lift {S : ShortComplex (ModuleCat.{0} ℤ)}
    (hS : S.ShortExact) (x : G.obj S.X₂) (hx : G.map S.g x = 0) :
    ∃ y : G.obj S.X₁, G.map S.f y = x :=
  (ShortComplex.moduleCat_exact_iff (S.map G)).1
    (native_coextension_map_shortExact hS).exact x hx

/-- **The actual native coextension sequence lifts every original projective-source map.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native $G$, actual short exact integer-module
$S=(X_1\to^iX_2\to^pX_3)$, original projective $Q:\operatorname{ModuleCat}^{0}(R)$
and actual $f:Q\to G(X_2)$ with $f;G(p)=0$.
There is an actual $b:Q\to G(X_1)$ with $b;G(i)=f$.
The proved actual mapped short exact sequence and native projective lift supply
the original map. No mapped projectivity, expected lift or exactness of $G$ is
assumed as an input premise.

Source: derived here. -/
lemma native_coextension_projective_source_lift {S : ShortComplex (ModuleCat.{0} ℤ)}
    (hS : S.ShortExact) {Q : C} [Projective Q]
    (f : Q ⟶ G.obj S.X₂) (hf : f ≫ G.map S.g = 0) :
    ∃ b : Q ⟶ G.obj S.X₁, b ≫ G.map S.f = f := by
  let b := (native_coextension_map_shortExact hS).exact.liftFromProjective f hf
  exact ⟨b, (native_coextension_map_shortExact hS).exact.liftFromProjective_comp f hf⟩

end MathlibExtTest.IntegralDualNumberNativeCoextensionShortExact
