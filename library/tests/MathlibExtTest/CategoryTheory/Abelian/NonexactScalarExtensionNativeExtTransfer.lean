/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransfer
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionCriterion
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic

/-!
# An actual nonzero native Ext transfer for scalar extension from integers to modulo four

The left source functor is native extension of scalars from integers to modulo
four; its right adjoint is exact integer restriction. The original modulo-two
quotient of the regular modulo-four module has a native kernel short exact
sequence. Its underlying integer sequence has no section. Precomposing its
class with the native adjunction counit gives an actual coefficient class whose
source-unit transfer is nonzero, without an exactness premise on the left functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.NonexactScalarExtensionNativeExtTransfer

abbrev R := ZMod 4
abbrev S := ZMod 2
abbrev C := ModuleCat.{0} ℤ
abbrev D := ModuleCat.{0} R
abbrev scalarMap : ℤ →+* R := Int.castRingHom R
abbrev F : C ⥤ D := ModuleCat.extendScalars scalarMap
abbrev G : D ⥤ C := ModuleCat.restrictScalars scalarMap
abbrev nativeAdjunction : F ⊣ G := ModuleCat.extendRestrictScalarsAdj scalarMap
abbrev P : D := ModuleCat.of R R
abbrev quotientMap : R →+* S := ZMod.castHom (by decide : 2 ∣ 4) S
abbrev M : D := (ModuleCat.restrictScalars quotientMap).obj (ModuleCat.of S S)

private instance : G.Additive := by infer_instance
private instance : PreservesFiniteLimits G := by infer_instance
private instance : PreservesFiniteColimits G := by infer_instance

/-- **The actual modulo-four regular module maps onto modulo two.**
Fix $R=\mathbb Z/4$, $S=\mathbb Z/2$, original
$D=\operatorname{ModuleCat}^{0}(R)$, regular $P=R$ and $M=S$ restricted along
the actual quotient $q:R\to S$. The original morphism $\pi:P\to M$ is $q$.
The ring-homomorphism addition and multiplication laws give its original linearity.

Source: derived here. -/
def projection : P ⟶ M := ModuleCat.ofHom
  { toFun := quotientMap
    map_add' x y := quotientMap.map_add x y
    map_smul' r x := by
      change quotientMap (r * x) = quotientMap r * quotientMap x
      exact quotientMap.map_mul r x }

private instance : Epi projection :=
  (ModuleCat.epi_iff_surjective projection).2
    (ZMod.castHom_surjective (by decide : 2 ∣ 4))

/-- **The actual quotient gives the native original kernel short complex.**
Fix $R=\mathbb Z/4$, regular $P=R$, actual quotient $\pi:P\to M=\mathbb Z/2$
and original $D=\operatorname{ModuleCat}^{0}(R)$.
The original short complex is $\ker\pi\to P\xrightarrow{\pi}M$ using the
native kernel sequence; it introduces no supplied exact row.

Source: derived here. -/
def originalSequence : ShortComplex D := ShortComplex.kernelSequence projection

/-- **The actual native quotient kernel sequence is short exact.**
For the original modulo-four quotient $\pi:P\to M$, its native kernel sequence
is exact, its first arrow is monic and its final arrow is epic.
Native kernel-sequence exactness and actual quotient surjectivity prove these
three properties of the original short complex.

Source: derived here. -/
lemma originalSequence_shortExact : originalSequence.ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact projection)
    (by infer_instance) (by infer_instance)

private lemma odd_not_two_torsion :
    ∀ x : G.obj P, (G.map projection).hom x = (1 : G.obj M) → (2 : ℤ) • x ≠ 0 := by
  decide

/-- **The actual integer restriction of the modulo-four quotient has no section.**
Fix native integer restriction $G$, the original $P=\mathbb Z/4$,
$M=\mathbb Z/2$ and actual quotient $\pi:P\to M$.
There is no original integer-linear $s:GM\to GP$ with $s;G\pi=\mathrm{id}_{GM}$.
Evaluating at $1$ would give an odd modulo-four element killed by integer doubling.
Linearity kills its doubling, while the actual finite coefficient values exclude it.

Source: derived here. -/
lemma integer_projection_no_section :
    ¬ ∃ s : G.obj M ⟶ G.obj P, s ≫ G.map projection = 𝟙 (G.obj M) := by
  rintro ⟨s, hs⟩
  have hπ := congrArg (fun a : G.obj M ⟶ G.obj M => a.hom (1 : G.obj M)) hs
  change (G.map projection).hom (s.hom (1 : G.obj M)) = (1 : G.obj M) at hπ
  have hz : (2 : ℤ) • (1 : G.obj M) = 0 := by decide
  have h2 := s.hom.map_smul (2 : ℤ) (1 : G.obj M)
  rw [hz, map_zero] at h2
  exact odd_not_two_torsion (s.hom (1 : G.obj M)) hπ h2.symm

/-- **The actual native quotient extension remains nonzero after integer restriction.**
Fix the original native short exact $\ker\pi\to P\to M$ over modulo four
and exact integer restriction $G$.
Its native class has nonzero actual image in
$\operatorname{Ext}^1_{\mathbb Z}(GM,G\ker\pi)$.
Native exact mapping identifies this class with the actual integer short exact
sequence, and the canonical zero-class section criterion contradicts the proved
absence of an integer section.

Source: derived here. -/
lemma integer_restriction_extClass_ne_zero :
    (originalSequence_shortExact.extClass.mapExactFunctor G :
      Ext.{0} (G.obj M) (G.obj (kernel projection)) 1) ≠ 0 := by
  intro h
  have hg := originalSequence_shortExact.map_of_exact G
  have hz : hg.extClass = 0 := by
    simpa only [Ext.mapExactFunctor_extClass G] using h
  exact integer_projection_no_section ((hg.extClass_eq_zero_iff_exists_section).1 hz)

/-- **The actual adjunction counit gives a native coefficient prelift of the quotient class.**
Fix scalar extension/restriction $F\dashv G$ from integers to modulo four,
the original $M=\mathbb Z/2$ and actual native quotient class $[T]$.
The prelift is $[\varepsilon_M];[T]\in
\operatorname{Ext}^1_{\mathbb Z/4}(FGM,\ker\pi)$.
The native counit supplies its original morphism; no expected lift or projective
image of $GM$ is provided.

Source: derived here. -/
def counitPrelift : Ext.{0} (F.obj (G.obj M)) (kernel projection) 1 :=
  (Ext.mk₀ (nativeAdjunction.counit.app M)).comp
    originalSequence_shortExact.extClass (zero_add 1)

/-- **The actual counit prelift has a nonzero original integer source-unit transfer.**
Fix native scalar extension/restriction $F\dashv G$ from integers to modulo four
and the actual counit prelift of the native modulo-two quotient extension.
Transferring this class along the actual unit at $GM$ and the identity of
$G\ker\pi$ is nonzero in $\operatorname{Ext}^1_{\mathbb Z}(GM,G\ker\pi)$.
The native right triangle identifies its transfer with the proved nonzero
integer restriction image. Exactness is required only of $G$.

Source: derived here. -/
lemma counitPrelift_transfer_ne_zero :
    Ext.unitSourceExtTransfer F G nativeAdjunction.unit (𝟙 (G.obj (kernel projection)))
      1 counitPrelift ≠ 0 := by
  rw [counitPrelift, Ext.unitSourceExtTransfer_counit F G nativeAdjunction]
  exact integer_restriction_extClass_ne_zero

/-- **The actual native counit prelift is itself nonzero.**
For native integer-to-modulo-four scalar extension and the actual modulo-two
quotient extension, the counit prelift is nonzero.
Its actual additive source-unit transfer is proved nonzero, whereas the native
transfer sends the original zero class to zero.

Source: derived here. -/
lemma counitPrelift_ne_zero : counitPrelift ≠ 0 := by
  intro h
  apply counitPrelift_transfer_ne_zero
  rw [h, map_zero]

/-- **The actual scalar-extended source of the nonzero counit prelift is not projective.**
Fix native scalar extension/restriction $F\dashv G$ from integers to modulo four
and the original $M=\mathbb Z/2$. The actual $FGM$ is not projective.
Projectivity would lift its native counit $FGM\to M$ through the actual epic
quotient $P\to M$, making the counit prelift class zero by the native Ext-class
composition law. Its proved nonzero transfer excludes that lift.

Source: derived here. -/
lemma scalar_extended_source_not_projective : ¬ Projective (F.obj (G.obj M)) := by
  intro h
  letI := h
  let l := Projective.factorThru (nativeAdjunction.counit.app M) projection
  have hl : l ≫ projection = nativeAdjunction.counit.app M :=
    Projective.factorThru_comp (nativeAdjunction.counit.app M) projection
  apply counitPrelift_ne_zero
  rw [counitPrelift, ← hl, ← Ext.mk₀_comp_mk₀_assoc,
    originalSequence_shortExact.comp_extClass, Ext.comp_zero]

end MathlibExtTest.NonexactScalarExtensionNativeExtTransfer
