/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientProjectiveHomologyDetection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourScalarRestrictionReadoutTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourDoubleComplexProjectiveTests

/-!
# Actual ordinary homology operators detected through scalar restriction

The original integer complex with a free mod-four module in every degree has zero
differentials. Its actual multiplication-by-two chain map has a nonzero, nonmonic
homology map in every integer degree. The nonzero doubled input and its coefficient
readout kernel give the projective-generator monicity obstruction. The identity
input's nonzero readout shows that the ordinary homology operator itself is nonzero.
These tests use the original separating free generator, while its restricted integer
module is genuinely nonprojective.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourRestrictedHomologyMap

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourScalarRestrictionReadout

private abbrev D := ModuleCat.{0} ℤ
private abbrev ρ : C ⥤ D := ModuleCat.restrictScalars (Int.castRingHom R)
private instance : ρ.Additive := by infer_instance
private instance : ρ.Faithful := by infer_instance
private instance : PreservesFiniteLimits ρ := by infer_instance
private instance : PreservesFiniteColimits ρ := by infer_instance
private instance : Projective P := by infer_instance
private instance : ρ.PreservesHomology := exactCoefficientPreservesHomology ρ

/-- **The actual original chain map multiplies every free term by two.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, $P=R$ and the original
unbounded integer complex $Z^n=P,d_Z=0$. The native chain map
$q=2\,\mathrm{id}_Z:Z\to Z$ has component $q^n=2\,\mathrm{id}_P$ in every
integer degree. Its scalar is the original integer two.

Source: derived here. -/
def doubleZeroMap : zeroComplex ⟶ zeroComplex := (2 : ℤ) • 𝟙 zeroComplex

private lemma identity_readout_sigma (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n) :
    coefficientHomologyReadout ρ ρ (𝟙 ρ) P zeroComplex n x =
      singleSourceHomologyComparison (ρ.obj P)
        ((ρ.mapHomologicalComplex (.up ℤ)).obj zeroComplex) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex ρ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom ρ x)) := by
  have h : (((𝟙 ρ).mapHomologicalComplex (.up ℤ)).app zeroComplex) =
      𝟙 ((ρ.mapHomologicalComplex (.up ℤ)).obj zeroComplex) := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  change _ ≫ HomologicalComplex.homologyMap
    (((𝟙 ρ).mapHomologicalComplex (.up ℤ)).app zeroComplex) n = _
  rw [h, HomologicalComplex.homologyMap_id, Category.comp_id]

/-- **The coefficient operator is the actual restricted original chain-map operator.**
For $R=\mathbb Z/4$, free $P=R$, original $Z^n=P,d=0$, integer scalar restriction
$\rho$, $n\in\mathbb Z$, $q=2\,\mathrm{id}_Z$, $\tau=2\,\mathrm{id}_\rho$ and
original class $x$, the actual equality is
$r_{\tau,P,Z,n}(x)=r_{\mathrm{id}_\rho,P,Z,n}(q_*x)$.
The mapped components of $q$ equal the native components of $\tau_Z$, and the
original complex-map naturality identifies the homology readout.

Source: derived here. -/
lemma twiceRestriction_model_readout (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n) :
    coefficientHomologyReadout ρ ρ twiceRestriction P zeroComplex n x =
      coefficientHomologyReadout ρ ρ (𝟙 ρ) P zeroComplex n
        (CohomologyClass.postcompAddHom doubleZeroMap x) := by
  have h : ((twiceRestriction.mapHomologicalComplex (.up ℤ)).app zeroComplex) =
      (ρ.mapHomologicalComplex (.up ℤ)).map doubleZeroMap := by
    apply HomologicalComplex.hom_ext
    intro i
    change (2 : ℤ) • 𝟙 (ρ.obj (zeroComplex.X i)) =
      ρ.map ((2 : ℤ) • 𝟙 (zeroComplex.X i))
    simp only [Functor.map_zsmul, Functor.map_id]
  rw [← coefficientHomologyReadout_complex_naturality ρ ρ (𝟙 ρ) P doubleZeroMap n x,
    identity_readout_sigma]
  change _ ≫ HomologicalComplex.homologyMap
    (((twiceRestriction.mapHomologicalComplex (.up ℤ)).app zeroComplex)) n = _
  rw [h]

/-- **The native original homology operator is nonmonic in every integer degree.**
Fix $R=\mathbb Z/4$, free separating projective $P=R$, original $Z^n=P,d=0$,
$n\in\mathbb Z$, integer scalar restriction $\rho$ and $q=2\,\mathrm{id}_Z$.
The actual $H^n(q)$ is not monic. Its readout composite kills the genuine nonzero
original $u_n=[2\,\mathrm{id}_P]$, so the coefficient projective-generator test
fails. Projectivity of $\rho P$ is not used and is disproved by the preceding client.

Source: derived here. -/
lemma doubleZeroMap_homology_not_mono (n : ℤ) :
    ¬ Mono (HomologicalComplex.homologyMap doubleZeroMap n) := by
  intro h
  have htest := (homologyMap_mono_iff_coefficient_readouts_injective ρ ρ (𝟙 ρ)
    (fun (_ : Fin 1) => P)
    MathlibExtTest.ModFourDoubleComplexProjective.finiteProjectiveFamily_separating
    n doubleZeroMap).1 h (0 : Fin 1)
  have hz : coefficientHomologyReadout ρ ρ (𝟙 ρ) P zeroComplex n
      (CohomologyClass.postcompAddHom doubleZeroMap (doubledIdentityClass n)) = 0 := by
    rw [← twiceRestriction_model_readout]
    exact twiceRestriction_doubled_readout_zero n
  apply doubledIdentityClass_ne_zero n
  apply htest
  change coefficientHomologyReadout ρ ρ (𝟙 ρ) P zeroComplex n
      (CohomologyClass.postcompAddHom doubleZeroMap (doubledIdentityClass n)) =
    coefficientHomologyReadout ρ ρ (𝟙 ρ) P zeroComplex n
      (CohomologyClass.postcompAddHom doubleZeroMap 0)
  simpa only [map_zero] using hz

/-- **The same native homology operator is nonzero in every integer degree.**
For $R=\mathbb Z/4$, free $P=R$, original unbounded $Z^n=P,d=0$, integer scalar
restriction $\rho$, $n\in\mathbb Z$ and $q=2\,\mathrm{id}_Z$, one has
$H^n(q)\ne0$. Native exact-coefficient homology naturality would send zero
$H^n(q)$ to zero $H^n(\rho q)$, forcing the actual nonzero identity-class
readout $r_{2\mathrm{id}_\rho,P,Z,n}([\mathrm{id}_P])$ to vanish.

Source: derived here. -/
lemma doubleZeroMap_homology_ne_zero (n : ℤ) :
    HomologicalComplex.homologyMap doubleZeroMap n ≠ 0 := by
  intro h
  have hc : HomologicalComplex.homologyMap
      ((ρ.mapHomologicalComplex (.up ℤ)).map doubleZeroMap) n ≫
        ((zeroComplex.sc n).mapHomologyIso ρ).hom =
      ((zeroComplex.sc n).mapHomologyIso ρ).hom ≫
        ρ.map (HomologicalComplex.homologyMap doubleZeroMap n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map doubleZeroMap) ρ
  have hρ : HomologicalComplex.homologyMap
      ((ρ.mapHomologicalComplex (.up ℤ)).map doubleZeroMap) n = 0 := by
    apply (cancel_mono ((zeroComplex.sc n).mapHomologyIso ρ).hom).1
    rw [hc, h, ρ.map_zero, comp_zero, zero_comp]
  apply twiceRestriction_identity_readout_ne_zero n
  rw [twiceRestriction_model_readout,
    ← coefficientHomologyReadout_complex_naturality ρ ρ (𝟙 ρ) P doubleZeroMap n,
    hρ, comp_zero]

end MathlibExtTest.ModFourRestrictedHomologyMap
