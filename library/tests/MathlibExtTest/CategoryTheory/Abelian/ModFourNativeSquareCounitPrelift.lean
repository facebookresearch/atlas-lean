/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.NonexactScalarExtensionNativeExtTransfer
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# A genuine positive degree-two modulo-four coefficient class and its counit prelift

The actual self-extension of modulo two has regular modulo four in its middle.
Native projectivity of that middle object and Ext exactness show that the square
of its nonzero native class is nonzero. The native integer scalar adjunction has
an actual coefficient counit section: the additive source-unit map is promoted
by the native modulo-four linear-map constructor. It therefore gives a nonzero
counit prelift of the degree-two class, without a supplied group isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.ModFourNativeSquareCounitPrelift

open MathlibExtTest.NonexactScalarExtensionNativeExtTransfer

private instance : G.Additive := by infer_instance
private instance : PreservesFiniteLimits G := by infer_instance
private instance : PreservesFiniteColimits G := by infer_instance
private instance : G.Faithful := by infer_instance
private instance : Projective P := by infer_instance

/-- **The actual modulo-two module embeds as the even elements of modulo four.**
Fix $R=\mathbb Z/4$, original $M=\mathbb Z/2$ restricted along $R\to\mathbb Z/2$,
and regular original $P=R$. The original map $i:M\to P$ sends $x$ to
$2\,\mathrm{val}(x)$ modulo four. Its finite additive laws and the native
modulo-four linear-map constructor give its actual original linearity.

Source: derived here. -/
def inclusion : M ⟶ P := ModuleCat.ofHom
  (({ toFun := fun x => (2 : R) * (x.val : R)
      map_zero' := by decide
      map_add' x y := by
        have h : ∀ x y : M, (2 : R) * ((x + y).val : R) =
          (2 : R) * (x.val : R) + (2 : R) * (y.val : R) := by decide
        exact h x y } : M →+ P).toZModLinearMap 4)

private instance : Mono inclusion :=
  (ModuleCat.mono_iff_injective inclusion).2 (by decide)

private lemma inclusion_projection_zero : inclusion ≫ projection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change quotientMap ((2 : R) * (x.val : R)) = 0
  exact (show ∀ x : M, quotientMap ((2 : R) * (x.val : R)) = 0 by decide) x

/-- **The actual modulo-two self-extension uses native original maps.**
Fix $R=\mathbb Z/4$, original $M=\mathbb Z/2$, regular $P=R$, actual
even-element inclusion $i$ and original quotient $\pi$.
The original short complex is $M\xrightarrow{i}P\xrightarrow{\pi}M$.
Its zero composite is the proved finite original coefficient equality.

Source: derived here. -/
def selfSequence : ShortComplex D :=
  ShortComplex.mk inclusion projection (by exact inclusion_projection_zero)

/-- **The actual modulo-two self-extension is short exact.**
For the original $M\xrightarrow{i}P\xrightarrow{\pi}M$ over modulo four,
the original kernel elements of $\pi$ are exactly the actual even-element image
of $i$. The native module-category exactness criterion, monicity of $i$ and
original quotient surjectivity prove short exactness.

Source: derived here. -/
lemma selfSequence_shortExact : selfSequence.ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff]
    exact (show ∀ x : P, projection x = 0 → ∃ y : M, inclusion y = x by decide)
  · infer_instance
  · exact (ModuleCat.epi_iff_surjective projection).2
      (ZMod.castHom_surjective (by decide : 2 ∣ 4))

/-- **The actual self-extension has a nonzero native degree-one class.**
Fix the original short exact $M\to P\to M$ over modulo four.
Its actual native class is nonzero. An original section would restrict to an
integer section of the quotient, contrary to the proved original integer
no-section criterion.

Source: derived here. -/
lemma self_extClass_ne_zero : selfSequence_shortExact.extClass ≠ (0 : Ext.{0} M M 1) := by
  intro h
  obtain ⟨s, hs⟩ := (selfSequence_shortExact.extClass_eq_zero_iff_exists_section).1 h
  apply integer_projection_no_section
  refine ⟨G.map s, ?_⟩
  rw [← G.map_comp, hs, G.map_id]

/-- **The actual native square of the self-extension class is nonzero.**
Fix the original modulo-four self-extension $M\to P\to M$ and its actual
native class $e\in\operatorname{Ext}^1_R(M,M)$.
Then $e;e\ne0$ in degree two. Native contravariant Ext exactness would otherwise
lift $e$ from $\operatorname{Ext}^1_R(P,M)$, which vanishes because the actual
regular middle module $P$ is projective.

Source: derived here. -/
lemma self_extClass_square_ne_zero :
    selfSequence_shortExact.extClass.comp selfSequence_shortExact.extClass
      (show 1 + 1 = 2 by decide) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ selfSequence_shortExact M
    selfSequence_shortExact.extClass (show 1 + 1 = 2 by decide) h
  have hz : a = 0 := Ext.eq_zero_of_projective a
  rw [hz, Ext.comp_zero] at ha
  exact self_extClass_ne_zero ha.symm

/-- **Native additive promotion gives an actual coefficient section of the scalar counit.**
Fix native integer-to-modulo-four scalar extension/restriction $F\dashv G$
and any actual coefficient module $Y:D$.
The actual source-unit map $\eta_{GY}$ is additive on the underlying groups.
The native modulo-four constructor promotes that same additive map to an
original coefficient morphism $Y\to FGY$. Its values remain the original unit values.

Source: derived here. -/
def nativeCounitSection (Y : D) : Y ⟶ F.obj (G.obj Y) := ModuleCat.ofHom
  (((nativeAdjunction.unit.app (G.obj Y)).hom.toAddMonoidHom :
    Y →+ F.obj (G.obj Y)).toZModLinearMap 4)

/-- **The actual promoted unit is the original coefficient counit's section.**
Fix native integer-to-modulo-four $F\dashv G$ and actual $Y:D$.
The actual coefficient maps satisfy $\sigma_Y;\varepsilon_Y=\mathrm{id}_Y$.
Integer restriction reads $\sigma_Y$ as the original source unit, and the
native right triangle gives the equation. Faithfulness of actual restriction
then reflects this morphism equality.

Source: derived here. -/
lemma nativeCounitSection_comp (Y : D) :
    nativeCounitSection Y ≫ nativeAdjunction.counit.app Y = 𝟙 Y := by
  apply G.map_injective
  rw [G.map_comp, G.map_id]
  have hs : G.map (nativeCounitSection Y) = nativeAdjunction.unit.app (G.obj Y) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    rfl
  rw [hs, nativeAdjunction.right_triangle_components Y]

/-- **The actual native square has a coefficient counit prelift in degree two.**
Fix the original modulo-four self-extension class $e$ and actual
integer-scalar adjunction $F\dashv G$.
The coefficient degree-two class is
$[\varepsilon_M];(e;e)\in\operatorname{Ext}^2_R(FGM,M)$.
It uses the actual native counit and native Yoneda product.

Source: derived here. -/
def squareCounitPrelift : Ext.{0} (F.obj (G.obj M)) M 2 :=
  (Ext.mk₀ (nativeAdjunction.counit.app M)).comp
    (selfSequence_shortExact.extClass.comp selfSequence_shortExact.extClass
      (show 1 + 1 = 2 by decide)) (zero_add 2)

/-- **The actual coefficient counit prelift of the native square is nonzero.**
Fix the original modulo-four self-extension class $e$ and actual counit prelift.
Precomposing with the proved native counit section returns $e;e\ne0$.
Thus the degree-two coefficient prelift is nonzero; no group-isomorphism or
projectivity premise on the scalar-extended source is assumed.

Source: derived here. -/
lemma squareCounitPrelift_ne_zero : squareCounitPrelift ≠ 0 := by
  intro h
  have hs : (Ext.mk₀ (nativeCounitSection M)).comp squareCounitPrelift (zero_add 2) =
      selfSequence_shortExact.extClass.comp selfSequence_shortExact.extClass
        (show 1 + 1 = 2 by decide) := by
    rw [squareCounitPrelift, Ext.mk₀_comp_mk₀_assoc, nativeCounitSection_comp,
      Ext.mk₀_id_comp]
  rw [h, Ext.comp_zero] at hs
  exact self_extClass_square_ne_zero hs.symm

end MathlibExtTest.ModFourNativeSquareCounitPrelift
