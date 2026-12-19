/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.NonexactScalarExtensionNativeExtTransfer

/-!
# Actual failure of finite-limit preservation for integer-to-modulo-four scalar extension

The original multiplication-by-four map of the integer regular module is
monic. Native scalar extension sends it to zero on an actual nonzero target.
The native adjunction supplies a linear evaluation of the unit generator,
proving that generator is nonzero without a chosen tensor isomorphism.
Consequently the left source functor used by the native Ext transfer is
genuinely nonexact.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.ScalarExtensionModFourFiniteLimitsFailure

open MathlibExtTest.NonexactScalarExtensionNativeExtTransfer

private instance : F.Additive := by infer_instance

abbrev OriginalFree : C := ModuleCat.of ℤ ℤ

/-- **The original integer regular module maps to the actual restricted modulo-four unit.**
Fix original $C=\operatorname{ModuleCat}^{0}(\mathbb Z)$, native integer-to-
modulo-four scalar extension/restriction $F\dashv G$ and regular $P=\mathbb Z/4$.
The actual original linear map $u:\mathbb Z\to GP$ sends $m$ to $m\cdot1$.
The original integer action supplies its additive and linear laws.

Source: derived here. -/
def integerToRegular : OriginalFree ⟶ G.obj P := ModuleCat.ofHom
  { toFun := fun m => m • (1 : G.obj P)
    map_add' m n := add_smul m n (1 : G.obj P)
    map_smul' r m := mul_smul r m (1 : G.obj P) }

/-- **The native scalar adjunction supplies an actual coefficient evaluation.**
Fix the actual original map $u:\mathbb Z\to GP$ and native $F\dashv G$.
The coefficient evaluation $v:F\mathbb Z\to P$ is the actual inverse image of
$u$ under the native adjunction hom equivalence.
This original adjunction construction supplies the map, without an expected
tensor isomorphism or a finite-limit preservation premise on $F$.

Source: derived here. -/
def nativeFreeEvaluation : F.obj OriginalFree ⟶ P :=
  (nativeAdjunction.homEquiv OriginalFree P).symm integerToRegular

/-- **The actual unit followed by coefficient evaluation recovers the original unit map.**
For native $F\dashv G$, original regular integers and actual evaluation $v$,
$\eta_{\mathbb Z};Gv=u$ as original integer-linear morphisms.
The native adjunction hom-equivalence/unit equation and its inverse law give
this exact original morphism equality.

Source: derived here. -/
lemma nativeFreeEvaluation_unit :
    nativeAdjunction.unit.app OriginalFree ≫ G.map nativeFreeEvaluation = integerToRegular := by
  rw [← nativeAdjunction.homEquiv_unit, nativeFreeEvaluation, Equiv.apply_symm_apply]

/-- **The actual scalar-extension unit generator is nonzero.**
For native integer-to-modulo-four scalar extension $F$, the actual element
$\eta_{\mathbb Z}(1)$ of $GF\mathbb Z$ is nonzero.
The proved original evaluation equation sends it to the actual nonzero
modulo-four element $1$; a zero generator would instead evaluate to zero.

Source: derived here. -/
lemma native_unit_generator_ne_zero :
    (nativeAdjunction.unit.app OriginalFree).hom (1 : ℤ) ≠ 0 := by
  intro h
  have he := congrArg (fun a : OriginalFree ⟶ G.obj P => a.hom (1 : ℤ))
    nativeFreeEvaluation_unit
  change (G.map nativeFreeEvaluation).hom
    ((nativeAdjunction.unit.app OriginalFree).hom (1 : ℤ)) =
      (1 : ℤ) • (1 : G.obj P) at he
  rw [one_smul, h, map_zero] at he
  exact (by decide : (0 : G.obj P) ≠ 1) he

/-- **Every actual modulo-four module is killed by integer multiplication by four.**
Fix original $D=\operatorname{ModuleCat}^{0}(\mathbb Z/4)$, any actual $Y:D$
and original $x:Y$. Then $4\cdot x=0$ for the actual integer action.
Four copies of the original ring unit sum to zero, and the module action
identifies their action with the fourfold integer sum.

Source: derived here. -/
lemma modulo_four_zsmul_zero (Y : D) (x : Y) : (4 : ℤ) • x = 0 := by
  have hR : (1 : R) + 1 + 1 + 1 = 0 := by decide
  have hx := congrArg (fun r : R => r • x) hR
  simp only [add_smul, one_smul, zero_smul] at hx
  calc
    (4 : ℤ) • x = ((x + x) + x) + x := by
      rw [show (4 : ℤ) = 1 + 1 + 1 + 1 by decide]
      simp only [add_smul, one_smul]
    _ = 0 := hx

/-- **The actual original multiplication-by-four morphism is monic.**
Fix original regular integers in $C=\operatorname{ModuleCat}^{0}(\mathbb Z)$.
The original endomorphism $d=4\cdot\mathrm{id}_{\mathbb Z}$ is monic.
Its carrier function is integer multiplication by the nonzero integer $4$,
and the native module-category monomorphism criterion reduces to cancellation.

Source: derived here. -/
lemma original_four_mono : Mono ((4 : ℤ) • (𝟙 OriginalFree)) := by
  apply (ModuleCat.mono_iff_injective ((4 : ℤ) • (𝟙 OriginalFree))).2
  intro x y h
  change (4 : ℤ) • x = (4 : ℤ) • y at h
  have hm : (4 : ℤ) * x = 4 * y := by simpa only [zsmul_eq_mul] using h
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hm

/-- **Native scalar extension sends the actual original monic four-map to zero.**
Fix native integer-to-modulo-four scalar extension $F$ and the original
endomorphism $d=4\cdot\mathrm{id}_{\mathbb Z}$.
Its actual coefficient morphism is zero on $F\mathbb Z$.
Native additive-functor integer-scalar mapping and the proved four-torsion law
of every actual modulo-four module compute this coefficient value.

Source: derived here. -/
lemma scalar_extension_four_zero : F.map ((4 : ℤ) • (𝟙 OriginalFree)) = 0 := by
  rw [F.map_zsmul, F.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : ℤ) • x = 0
  exact modulo_four_zsmul_zero (F.obj OriginalFree) x

/-- **The actual left source functor of the native Ext transfer does not preserve finite limits.**
Fix native integer-to-modulo-four scalar extension $F$.
The original monic four-map becomes the zero endomorphism of $F\mathbb Z$,
whose actual unit generator is nonzero. Thus $F$ does not preserve finite limits.
Otherwise it would preserve the monomorphism, making that zero carrier map
injective and forcing the actual nonzero generator to vanish.
The native Ext transfer needs exactness only of the right return functor $G$.

Source: derived here. -/
lemma scalar_extension_not_preserves_finite_limits : ¬ PreservesFiniteLimits F := by
  intro h
  letI := h
  letI := original_four_mono
  have hm : Mono (F.map ((4 : ℤ) • (𝟙 OriginalFree))) := by infer_instance
  haveI : Mono (0 : F.obj OriginalFree ⟶ F.obj OriginalFree) := by
    rw [← scalar_extension_four_zero]
    exact hm
  have hi := (ModuleCat.mono_iff_injective
    (0 : F.obj OriginalFree ⟶ F.obj OriginalFree)).1 (by infer_instance)
  have ht : (nativeAdjunction.unit.app OriginalFree).hom (1 : ℤ) = 0 := hi (by rfl)
  exact native_unit_generator_ne_zero ht

end MathlibExtTest.ScalarExtensionModFourFiniteLimitsFailure
