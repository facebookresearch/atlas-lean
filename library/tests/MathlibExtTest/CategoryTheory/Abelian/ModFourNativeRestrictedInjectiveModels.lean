/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutModelMaps
public import MathlibExtTest.CategoryTheory.Abelian.ModFourScalarRestrictionReadoutTests
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Two native injective models retain the nonzero restricted original unit class

The mod-four free module has an actual chosen injective resolution and the native
resolution constructed from injective presentations. The native descent of its
identity gives a heterogeneous resolution map with its own augmentation law.
The original single-source unit class is nonzero; both actual model readouts retain
it after integer restriction, where the restricted source is not projective.
Their equality comes from the original augmentation and literal native cocycles,
without assuming that either mapped resolution is injective over the integers.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNativeRestrictedInjectiveModels

open MathlibExtTest.ModFourAllPositiveExt

private abbrev D := ModuleCat.{0} ℤ
private abbrev ρ : C ⥤ D := ModuleCat.restrictScalars (Int.castRingHom R)
private abbrev S := (CochainComplex.singleFunctor C 0).obj P
private abbrev ε : S.X 0 ≅ P := HomologicalComplex.singleObjXSelf (.up ℤ) 0 P
private instance : ρ.Additive := by infer_instance
private instance : ρ.Faithful := by infer_instance
private instance : PreservesFiniteLimits ρ := by infer_instance
private instance : PreservesFiniteColimits ρ := by infer_instance
private instance : Projective P := by infer_instance
private instance : EnoughInjectives C := by infer_instance

/-- **The original native single-source unit is a degree-zero class.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, free projective $P=R$,
native $S=P[0]$ and $\varepsilon:S^0\cong P$. The actual cycle
$\varepsilon^{-1}:P\to S^0$ defines $u=[\varepsilon^{-1}]$ in
$H^0\operatorname{Hom}(P[0],S)$. The target differential vanishes in the native
single complex, so the cycle condition is earned directly.

Source: derived here. -/
def singleUnitClass : CohomologyClass S S 0 :=
  .mk (Cocycle.fromSingleMk (K := S) ε.inv (zero_add 0) 1 rfl
    (by rw [HomologicalComplex.single_obj_d, comp_zero]))

/-- **The actual original single unit class is nonzero.**
For $R=\mathbb Z/4$, free $P=R$, native $S=P[0]$ and
$\varepsilon:S^0\cong P$, the class $u=[\varepsilon^{-1}]$ is nonzero.
A native incoming primitive would satisfy $b;d_S^{-1,0}=\varepsilon^{-1}$,
but this differential is zero. Composition with $\varepsilon$ and evaluation
at $1\in R$ contradict $1\ne0$.

Source: derived here. -/
lemma singleUnitClass_ne_zero : singleUnitClass ≠ 0 := by
  intro h
  have hz := (CohomologyClass.mk_eq_zero_iff
    (Cocycle.fromSingleMk (K := S) ε.inv (zero_add 0) 1 rfl
      (by rw [HomologicalComplex.single_obj_d, comp_zero]))).1 h
  obtain ⟨b, hb⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff (K := S)
    ε.inv (zero_add 0) 1 rfl
    (by rw [HomologicalComplex.single_obj_d, comp_zero]) (-1) (by norm_num)).1 hz
  rw [HomologicalComplex.single_obj_d, comp_zero] at hb
  have hid : 𝟙 P = (0 : P ⟶ P) := by
    calc
      _ = ε.inv ≫ ε.hom := ε.inv_hom_id.symm
      _ = 0 := by rw [← hb, zero_comp]
  have he := congrArg (fun f : P ⟶ P => f (1 : R)) hid
  change (1 : R) = 0 at he
  exact (by decide : (1 : R) ≠ 0) he

/-- **The first model is the actual chosen native injective resolution.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$ and $P=R$.
Native enough injectives of this module category earn an injective resolution of
$P$; $I=\operatorname{injectiveResolution}(P)$ is the existing native choice.
No injectivity outcome is supplied as a new premise.

Source: derived here. -/
def chosenResolution : InjectiveResolution P := injectiveResolution P

/-- **The second model is the native resolution built from injective presentations.**
For $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$ and $P=R$,
let $J=\operatorname{InjectiveResolution.of}(P)$. The native construction uses
actual injective presentations and their cokernel primitives. It supplies the
augmentation and quasi-isomorphism as part of the resolution data.

Source: derived here. -/
def underResolution : InjectiveResolution P := InjectiveResolution.of P

/-- **The native descent gives the actual comparison of the two original models.**
Fix $R=\mathbb Z/4$, $P=R$, chosen native resolution $I$ and native presentation
resolution $J$. The actual map $v:\operatorname{InjectiveResolution.Hom}
(I,J,\mathrm{id}_P)$ has underlying natural-number complex map
$\operatorname{desc}(\mathrm{id}_P,J,I)$. Its required degree-zero augmentation
equation is native $\operatorname{desc\_commutes\_zero}$.

Source: derived here. -/
def nativeChosenUnderMap :
    InjectiveResolution.Hom chosenResolution underResolution (𝟙 P) where
  hom := InjectiveResolution.desc (𝟙 P) underResolution chosenResolution
  ι_f_zero_comp_hom_f_zero := by
    simpa only [Functor.map_id, HomologicalComplex.id_f, Category.id_comp] using
      InjectiveResolution.desc_commutes_zero (𝟙 P) underResolution chosenResolution

/-- **The actual integer-extended model map retains the original augmentation.**
For $R=\mathbb Z/4$, $P=R$, native models $I,J$ and their actual native descent
$v$, the extended map $v.\mathrm{hom}':I_{\mathbb Z}\to J_{\mathbb Z}$ obeys
$\iota_I;v.\mathrm{hom}'=\iota_J$. The native heterogeneous resolution map
supplies this equation, with no derived-category or Ext comparison premise.

Source: derived here. -/
lemma nativeChosenUnderMap_augmentation :
    chosenResolution.ι' ≫ nativeChosenUnderMap.hom' = underResolution.ι' := by
  simpa only [Functor.map_id, Category.id_comp] using
    nativeChosenUnderMap.ι'_comp_hom'

/-- **The original unit class has an actual representative in the chosen model.**
Fix $R=\mathbb Z/4$, $P=R$, native $S=P[0]$, unit class
$u=[\varepsilon^{-1}]$, and chosen native injective resolution $I$.
The class $u_I=(\iota_I)_*u\in H^0\operatorname{Hom}(P[0],I_{\mathbb Z})$
uses the original native augmentation and quotient postcomposition.

Source: derived here. -/
def chosenUnitClass : CohomologyClass S chosenResolution.cochainComplex 0 :=
  CohomologyClass.postcompAddHom chosenResolution.ι' singleUnitClass

/-- **The actual chosen-model unit class remains nonzero.**
For $R=\mathbb Z/4$, projective $P=R$, native $S=P[0]$, nonzero unit class $u$,
chosen injective resolution $I$ and integer scalar restriction $\rho$,
the original $u_I=(\iota_I)_*u$ is nonzero. Native quasi-isomorphism of the
augmentation and coefficient-model zero reflection prove it, without requiring
projectivity of the nonprojective integer module $\rho P$.

Source: derived here. -/
lemma chosenUnitClass_ne_zero : chosenUnitClass ≠ 0 := by
  intro h
  have hz : coefficientHomologyReadout ρ ρ (𝟙 ρ) P chosenResolution.cochainComplex 0
      chosenUnitClass = 0 := by rw [h, map_zero]
  exact singleUnitClass_ne_zero
    ((coefficientHomologyReadout_model_reflects_zero ρ ρ (𝟙 ρ) P
      chosenResolution.ι' 0 singleUnitClass).1 hz)

/-- **The actual model comparison gives the same original augmentation class.**
Fix $R=\mathbb Z/4$, free $P=R$, native $S=P[0]$, $\varepsilon:S^0\cong P$,
$u=[\varepsilon^{-1}]$, native injective models $I,J$ and the actual descent $v$.
The original native quotient equality is $v.\mathrm{hom}'_*(u_I)=(\iota_J)_*u$.
The literal augmentation equation identifies the actual single-source cocycles;
it does not assert equality of arbitrary derived comparison factories.

Source: derived here. -/
lemma nativeChosenUnderMap_unit_class :
    CohomologyClass.postcompAddHom nativeChosenUnderMap.hom' chosenUnitClass =
      CohomologyClass.postcompAddHom underResolution.ι' singleUnitClass := by
  have h₀ : chosenResolution.ι'.f 0 ≫ nativeChosenUnderMap.hom'.f 0 =
      underResolution.ι'.f 0 :=
    congrArg (fun f : S ⟶ underResolution.cochainComplex => f.f 0)
      nativeChosenUnderMap_augmentation
  have he : (ε.inv ≫ chosenResolution.ι'.f 0) ≫ nativeChosenUnderMap.hom'.f 0 =
      ε.inv ≫ underResolution.ι'.f 0 := by rw [Category.assoc, h₀]
  simp only [chosenUnitClass, singleUnitClass, CohomologyClass.postcompAddHom_mk,
    ← Cocycle.fromSingleMk_postcomp]
  apply congrArg CohomologyClass.mk
  apply Subtype.ext
  change Cochain.fromSingleMk
      ((ε.inv ≫ chosenResolution.ι'.f 0) ≫ nativeChosenUnderMap.hom'.f 0) (zero_add 0) =
    Cochain.fromSingleMk (ε.inv ≫ underResolution.ι'.f 0) (zero_add 0)
  exact congrArg (fun f : P ⟶ underResolution.cochainComplex.X 0 =>
    Cochain.fromSingleMk (K := underResolution.cochainComplex) f (zero_add 0)) he

/-- **The actual compared model has a nonzero integer-restricted homology readout.**
For $R=\mathbb Z/4$, projective $P=R$, native chosen and presentation models $I,J$,
their actual descent $v$, and $u_I=(\iota_I)_*[\varepsilon^{-1}]$, the actual
$r_{\mathrm{id}_\rho,P,J_{\mathbb Z},0}(v.\mathrm{hom}'_*u_I)$ is nonzero.
Native model reflection retains the nonzero original class although $\rho P$ is
nonprojective. Neither mapped injective resolution is asserted to be injective.

Source: derived here. -/
lemma compared_restricted_unit_readout_ne_zero :
    coefficientHomologyReadout ρ ρ (𝟙 ρ) P underResolution.cochainComplex 0
      (CohomologyClass.postcompAddHom nativeChosenUnderMap.hom' chosenUnitClass) ≠ 0 := by
  intro h
  exact chosenUnitClass_ne_zero
    ((coefficientHomologyReadout_nativeInjectiveHom_reflects_zero ρ ρ (𝟙 ρ) P
      chosenResolution underResolution nativeChosenUnderMap 0 chosenUnitClass).1 h)

/-- **The two actual coefficient readouts agree on the original unit.**
Fix $R=\mathbb Z/4$, free $P=R$, native unit $u$, native injective models $I,J$,
actual native descent $v$, integer scalar restriction $\rho$ and its identity
coefficient. The coefficient readout of $v.\mathrm{hom}'_*u_I$ equals that of
$(\iota_J)_*u$. Equality follows from the earned original class equality and
the existing additive readout; no comparison isomorphism is supplied.

Source: derived here. -/
lemma compared_restricted_unit_readout_eq_original :
    coefficientHomologyReadout ρ ρ (𝟙 ρ) P underResolution.cochainComplex 0
        (CohomologyClass.postcompAddHom nativeChosenUnderMap.hom' chosenUnitClass) =
      coefficientHomologyReadout ρ ρ (𝟙 ρ) P underResolution.cochainComplex 0
        (CohomologyClass.postcompAddHom underResolution.ι' singleUnitClass) := by
  rw [nativeChosenUnderMap_unit_class]

end MathlibExtTest.ModFourNativeRestrictedInjectiveModels
