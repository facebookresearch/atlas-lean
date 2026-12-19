/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.LieModuleCat.UniversalEnveloping
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientFunctor
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.LieNaturality
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Transport
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Adjoint matrix coefficients, coinvariants and enveloping actions

Integer two-by-two matrices have a nonzero commutator. Its coefficient homology
class vanishes, while trace detects a nonzero identity-matrix class. Doubling
the coefficients acts nontrivially on that homology class. The representation
in the universal enveloping algebra retains the original nonzero Lie action.
-/

noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace MathlibExtTest.CoefficientRepresentation

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
local instance : LieRing Mat := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ Mat := LieAlgebra.ofAssociativeAlgebra
local instance : LieRingModule Mat Mat := lieRingSelfModule
local instance : LieModule ℤ Mat Mat := lieAlgebraSelfModule
private def e01 : Mat := !![0, 1; 0, 0]
private def e10 : Mat := !![0, 0; 1, 0]
private def diagonal : Mat := !![1, 0; 0, -1]
private lemma matrixBracket : ⁅e01, e10⁆ = diagonal := by
  change e01 * e10 - e10 * e01 = diagonal
  decide

local instance : LieRingModule Mat ℤ where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie _ _ _ := by simp
local instance : LieModule ℤ Mat ℤ where
  smul_lie r _ _ := by
    change (0 : ℤ) = r • (0 : ℤ)
    exact (smul_zero r).symm
  lie_smul r _ _ := by
    change (0 : ℤ) = r • (0 : ℤ)
    exact (smul_zero r).symm
local instance : LieModule.IsTrivial Mat ℤ := ⟨fun _ _ => rfl⟩

private def traceMap : Mat →ₗ⁅ℤ,Mat⁆ ℤ where
  toLinearMap := Matrix.traceLinearMap (Fin 2) ℤ ℤ
  map_lie' {x m} := by
    change Matrix.trace (x * m - m * x) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
private abbrev K := coefficientComplex ℤ Mat Mat
private def cl (m : Mat) : K.homology 0 := K.isoHomologyι₀.inv
  (K.pOpcycles 0 (exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ[ℤ] m))
private def readHomology : K.homology 0 →ₗ[ℤ] ℤ :=
  (coefficientHomologyZeroTrivialLinearEquiv ℤ Mat ℤ).toLinearMap.comp
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ Mat Mat traceMap) 0).hom

private lemma read_class (m : Mat) : readHomology (cl m) = Matrix.trace m := by
  change coefficientHomologyZeroTrivialLinearEquiv ℤ Mat ℤ
    ((HomologicalComplex.homologyMap (coefficientComplexMap ℤ Mat Mat traceMap) 0).hom
      (cl m)) = Matrix.trace m
  have h := coefficientHomologyMap_zero_class ℤ Mat Mat traceMap m
  exact (congrArg (coefficientHomologyZeroTrivialLinearEquiv ℤ Mat ℤ) h).trans
    (coefficientHomologyZeroTrivialLinearEquiv_class ℤ Mat ℤ (traceMap m))

example : cl diagonal = 0 := by
  have h := coefficientHomologyZero_lie_class ℤ Mat Mat e01 e10
  exact (congrArg cl matrixBracket).symm.trans h

private lemma read_identity : readHomology (cl (1 : Mat)) = 2 :=
  (read_class 1).trans (by decide : Matrix.trace (1 : Mat) = (2 : ℤ))
example : readHomology (cl (1 : Mat)) = 2 := read_identity
example : cl (1 : Mat) ≠ 0 := by
  intro hz
  exact (by decide : (2 : ℤ) ≠ 0)
    (read_identity.symm.trans ((congrArg readHomology hz).trans readHomology.map_zero))

private def doubled : Mat →ₗ⁅ℤ,Mat⁆ Mat := (2 : ℤ) • LieModuleHom.id
private def homologyDouble : K.homology 0 ⟶ K.homology 0 :=
  HomologicalComplex.homologyMap (coefficientComplexMap ℤ Mat Mat doubled) 0
private lemma doubled_value : readHomology (homologyDouble.hom (cl (1 : Mat))) = 4 := by
  have h := coefficientHomologyMap_zero_class ℤ Mat Mat doubled (1 : Mat)
  exact (congrArg readHomology h).trans
    ((read_class (doubled (1 : Mat))).trans (by decide))
example : readHomology (homologyDouble.hom (cl (1 : Mat))) = 4 := doubled_value
example : homologyDouble ≠ 𝟙 (K.homology 0) := by
  intro h
  have hp := congrArg
    (fun f : K.homology 0 ⟶ K.homology 0 => readHomology (f.hom (cl (1 : Mat)))) h
  have h42 : (4 : ℤ) = 2 := doubled_value.symm.trans (hp.trans read_identity)
  exact (by decide : (4 : ℤ) ≠ 2) h42

private abbrev M : LieModuleCat.{0} ℤ Mat := LieModuleCat.of ℤ Mat Mat
private abbrev U := UniversalEnvelopingAlgebra ℤ Mat
example : LieModuleCat.UniversalEnveloping.representation ℤ Mat M
    (UniversalEnvelopingAlgebra.ι ℤ e01) e10 = diagonal :=
  (LieModuleCat.UniversalEnveloping.representation_ι ℤ Mat M e01 e10).trans matrixBracket
example : LieModuleCat.UniversalEnveloping.representation ℤ Mat M
    (UniversalEnvelopingAlgebra.ι ℤ e01) e10 ≠ 0 := by
  have h := LieModuleCat.UniversalEnveloping.representation_ι ℤ Mat M e01 e10
  intro hz
  exact (by decide : diagonal ≠ 0) ((h.trans matrixBracket).symm.trans hz)
example : (LieModuleCat.UniversalEnveloping.unitIso ℤ Mat M).hom e10 = e10 :=
  LieModuleCat.UniversalEnveloping.unitIso_hom_apply ℤ Mat M e10

private def categoryDouble : M ⟶ M := LieModuleCat.ofHom ℤ Mat (X := M) (Y := M) doubled
example : (LieModuleCat.UniversalEnveloping.representMap ℤ Mat categoryDouble).hom e10 =
    (2 : ℤ) • e10 :=
  (LieModuleCat.UniversalEnveloping.representMap_apply ℤ Mat categoryDouble e10).trans rfl
example : (LieModuleCat.UniversalEnveloping.representMap ℤ Mat categoryDouble).hom e10 ≠ 0 := by
  have h := LieModuleCat.UniversalEnveloping.representMap_apply ℤ Mat categoryDouble e10
  intro hz
  exact (by decide : ((2 : ℤ) • e10 : Mat) ≠ 0) (h.symm.trans hz)

example : ((coefficientHomologyZeroNatIso ℤ Mat).app M).hom (cl e10) =
    ULift.up (LieSubmodule.Quotient.mk
      (N := ⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat M)⁆) e10) :=
  coefficientHomologyZeroNatIso_class ℤ Mat M e10

private abbrev T : LieModuleCat.{0} ℤ Mat := LieModuleCat.of ℤ Mat ℤ
private def collapseCoefficient : T →ₗ⁅ℤ,Mat⁆ LieModuleCat.restrictObj
    (0 : Mat →ₗ⁅ℤ⁆ Mat) T where
  toLinearMap := LinearMap.id
  map_lie' := by
    intro x m
    change (0 : ℤ) = 0
    rfl
example : coefficientLieAmbientMap ℤ Mat (0 : Mat →ₗ⁅ℤ⁆ Mat) T T collapseCoefficient
    (ExteriorAlgebra.ι ℤ e01 ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
  have h := coefficientLieAmbientMap_tmul ℤ Mat (0 : Mat →ₗ⁅ℤ⁆ Mat) T T
    collapseCoefficient (ExteriorAlgebra.ι ℤ e01) (show T from (1 : ℤ))
  refine h.trans ?_
  change ExteriorAlgebra.map (0 : Mat →ₗ[ℤ] Mat) (ExteriorAlgebra.ι ℤ e01) ⊗ₜ[ℤ]
    collapseCoefficient (show T from (1 : ℤ)) = 0
  rw [ExteriorAlgebra.map_apply_ι]
  simp

private abbrev canonical := (canonicalChainData ℤ Mat).complex
private def signedCoordinates (n : ℕ) : canonical.X n ≅ chainObject ℤ Mat n :=
  ((-1 : ℤˣ) ^ n) • Iso.refl _
example : ((ChainData.ofComplexIso ℤ Mat canonical signedCoordinates).hom.f 1).hom
    (exteriorPower.ιMulti ℤ 1 (fun _ => e01)) =
      -exteriorPower.ιMulti ℤ 1 (fun _ => e01) := by
  rw [ChainData.ofComplexIso_hom_f]
  change ((-1 : ℤ) • (𝟙 (chainObject ℤ Mat 1))).hom
    (exteriorPower.ιMulti ℤ 1 (fun _ => e01)) =
      -exteriorPower.ιMulti ℤ 1 (fun _ => e01)
  rw [neg_one_zsmul, ModuleCat.hom_neg, ModuleCat.hom_id,
    LinearMap.neg_apply, LinearMap.id_apply]

private def transportWord : ⋀[ℤ]^2 Mat :=
  exteriorPower.ιMulti ℤ 2 ![e01, e10]

private abbrev decodeOne := exteriorPower.oneEquiv ℤ Mat
private abbrev transportedData := ChainData.ofComplex ℤ Mat canonical signedCoordinates

private lemma canonical_word_boundary :
    decodeOne ((canonical.d 2 1).hom transportWord) = -diagonal := by
  rw [ChainData.complex_d_succ]
  change decodeOne (differential ℤ Mat 1 transportWord) = -diagonal
  rw [transportWord, differential_apply_ιMulti]
  have hi : Finset.Ici (0 : Fin 1) = {0} := by decide
  simp [bracketBoundary, decodeOne, Fin.sum_univ_one, hi, matrixBracket]

private lemma coordinate_one (a : ⋀[ℤ]^1 Mat) :
    (signedCoordinates 1).hom.hom a = -a := by
  change ((-1 : ℤ) • (𝟙 (chainObject ℤ Mat 1))).hom a = -a
  rw [neg_one_zsmul, ModuleCat.hom_neg, ModuleCat.hom_id,
    LinearMap.neg_apply, LinearMap.id_apply]

private lemma coordinate_two_inv (a : ⋀[ℤ]^2 Mat) :
    (signedCoordinates 2).inv.hom a = a := by
  have hp : (-1 : ℤˣ) ^ 2 = 1 := by decide
  have he : ((-1 : ℤˣ) ^ 2) • Iso.refl (canonical.X 2) =
      Iso.refl (canonical.X 2) :=
    (congrArg (fun z : ℤˣ => z • Iso.refl (canonical.X 2)) hp).trans
      (by
        apply Iso.ext
        change (1 : ℤ) • (𝟙 (canonical.X 2)) = 𝟙 (canonical.X 2)
        exact one_zsmul _)
  have hv := congrArg
    (fun e : canonical.X 2 ≅ canonical.X 2 => e.inv.hom a) he
  exact hv

private lemma transported_word :
    transportedData.d 1 transportWord = -((canonical.d 2 1).hom transportWord) := by
  change (signedCoordinates 1).hom.hom
      ((canonical.d 2 1).hom ((signedCoordinates 2).inv.hom transportWord)) = _
  have h := congrArg
    (fun a : ⋀[ℤ]^2 Mat => (signedCoordinates 1).hom.hom ((canonical.d 2 1).hom a))
      (coordinate_two_inv transportWord)
  exact h.trans (coordinate_one ((canonical.d 2 1).hom transportWord))

private lemma transported_boundary_value : decodeOne (transportedData.d 1 transportWord) =
    diagonal := by
  have h := congrArg decodeOne transported_word
  have hn : decodeOne (-((canonical.d 2 1).hom transportWord)) = diagonal :=
    (map_neg decodeOne _).trans
      ((congrArg Neg.neg canonical_word_boundary).trans (neg_neg diagonal))
  exact h.trans hn

example : decodeOne (transportedData.d 1 transportWord) = diagonal :=
  transported_boundary_value

example : decodeOne (transportedData.d 1 transportWord) 0 0 = 1 ∧
    decodeOne (transportedData.d 1 transportWord) 1 1 = -1 := by
  rw [transported_boundary_value]
  decide

example : transportedData.d 1 transportWord ≠ 0 := by
  intro hz
  have h := congrArg (fun a : ⋀[ℤ]^1 Mat => decodeOne a 0 0) hz
  have h1 := congrArg (fun a : Mat => a 0 0) transported_boundary_value
  have hdecode : decodeOne (0 : ⋀[ℤ]^1 Mat) = (0 : Mat) :=
    (exteriorPower.oneEquiv ℤ Mat).map_zero
  have hzero : decodeOne (0 : ⋀[ℤ]^1 Mat) 0 0 = 0 :=
    congrArg (fun a : Mat => a 0 0) hdecode
  exact (by decide : (1 : ℤ) ≠ 0) (h1.symm.trans (h.trans hzero))

example : transportedData.d 1 ≠ differential ℤ Mat 1 := by
  intro h
  have hv := congrArg (fun a : ⋀[ℤ]^1 Mat => decodeOne a 0 0)
    (LinearMap.congr_fun h transportWord)
  have hpos := congrArg (fun a : Mat => a 0 0) transported_boundary_value
  have hneg := congrArg (fun a : Mat => a 0 0) canonical_word_boundary
  have hbad : (1 : ℤ) = -1 := hpos.symm.trans (hv.trans hneg)
  exact (by decide : (1 : ℤ) ≠ -1) hbad

private abbrev bundledH0 := coefficientHomologyFunctor ℤ Mat 0
private abbrev bundledCoinvariants := coefficientCoinvariantsFunctor ℤ Mat
private def bundledTrace : M ⟶ T := LieModuleCat.ofHom ℤ Mat traceMap

private def trivialH0Class (a : ℤ) : bundledH0.obj T :=
  (coefficientComplex ℤ Mat T).isoHomologyι₀.inv
    ((coefficientComplex ℤ Mat T).pOpcycles 0
      (exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → Mat) ⊗ₜ[ℤ] a))

private def trivialCoinvariant (a : ℤ) : bundledCoinvariants.obj T :=
  ULift.up (LieSubmodule.Quotient.mk
    (N := ⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat T)⁆) a)

/-- The existing integer coefficient module has an actual zero action submodule. -/
private lemma trivialRelationsZero :
    (⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat T)⁆).toSubmodule = ⊥ := by
  have h : ⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat T)⁆ = ⊥ := by
    apply (LieSubmodule.lie_eq_bot_iff
      (⊤ : LieSubmodule ℤ Mat T) (⊤ : LieIdeal ℤ Mat)).2
    intro _ _ _ _
    rfl
  exact congrArg LieSubmodule.toSubmodule h

/-- Read the native quotient by this zero action, independently of the tested comparison. -/
private def readTrivialCoinvariants : bundledCoinvariants.obj T →ₗ[ℤ] ℤ :=
  ((⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat T)⁆).toSubmodule.quotEquivOfEqBot
    trivialRelationsZero).toLinearMap.comp ULift.moduleEquiv.toLinearMap

private lemma readTrivialCoinvariants_mk (a : ℤ) :
    readTrivialCoinvariants (trivialCoinvariant a) = a := by
  change (⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat T)⁆).toSubmodule.quotEquivOfEqBot
    trivialRelationsZero (LieSubmodule.Quotient.mk
      (N := ⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat T)⁆) a) = a
  exact Submodule.quotEquivOfEqBot_apply_mk _ _ a

private def homologyTraceRoute : bundledH0.obj M ⟶ bundledCoinvariants.obj T :=
  bundledH0.map bundledTrace ≫ ((coefficientHomologyZeroNatIso ℤ Mat).app T).hom

private def coinvariantTraceRoute : bundledH0.obj M ⟶ bundledCoinvariants.obj T :=
  ((coefficientHomologyZeroNatIso ℤ Mat).app M).hom ≫ bundledCoinvariants.map bundledTrace

private lemma homologyTraceRoute_class (m : Mat) :
    homologyTraceRoute.hom (cl m) = trivialCoinvariant (traceMap m) := by
  have hm : (bundledH0.map bundledTrace).hom (cl m) = trivialH0Class (traceMap m) :=
    coefficientHomologyMap_zero_class ℤ Mat Mat traceMap m
  have hq : ((coefficientHomologyZeroNatIso ℤ Mat).app T).hom (trivialH0Class (traceMap m)) =
      trivialCoinvariant (traceMap m) := coefficientHomologyZeroNatIso_class ℤ Mat T (traceMap m)
  change ((coefficientHomologyZeroNatIso ℤ Mat).app T).hom
    ((bundledH0.map bundledTrace).hom (cl m)) = _
  exact (congrArg ((coefficientHomologyZeroNatIso ℤ Mat).app T).hom hm).trans hq

private lemma coinvariantTraceRoute_class (m : Mat) :
    coinvariantTraceRoute.hom (cl m) = trivialCoinvariant (traceMap m) := by
  have hm : ((coefficientHomologyZeroNatIso ℤ Mat).app M).hom (cl m) =
      ULift.up (LieSubmodule.Quotient.mk
        (N := ⁅(⊤ : LieIdeal ℤ Mat), (⊤ : LieSubmodule ℤ Mat M)⁆) m) :=
    coefficientHomologyZeroNatIso_class ℤ Mat M m
  change (bundledCoinvariants.map bundledTrace).hom
    (((coefficientHomologyZeroNatIso ℤ Mat).app M).hom (cl m)) = _
  exact (congrArg (bundledCoinvariants.map bundledTrace).hom hm).trans
    (coefficientCoinvariantsFunctor_map_mk ℤ Mat bundledTrace m)

private lemma trace_identity_value : traceMap (1 : Mat) = 2 := by
  change Matrix.trace (1 : Mat) = 2
  decide

/-- Both bundled naturality routes through the nonidentity trace map read the same nonzero two. -/
example : homologyTraceRoute = coinvariantTraceRoute ∧
    readTrivialCoinvariants (homologyTraceRoute.hom (cl (1 : Mat))) = 2 ∧
    readTrivialCoinvariants (coinvariantTraceRoute.hom (cl (1 : Mat))) = 2 ∧
    homologyTraceRoute.hom (cl (1 : Mat)) ≠ 0 ∧
    coinvariantTraceRoute.hom (cl (1 : Mat)) ≠ 0 := by
  have hl : readTrivialCoinvariants (homologyTraceRoute.hom (cl (1 : Mat))) = 2 := by
    simpa only [homologyTraceRoute_class, readTrivialCoinvariants_mk] using trace_identity_value
  have hr : readTrivialCoinvariants (coinvariantTraceRoute.hom (cl (1 : Mat))) = 2 := by
    simpa only [coinvariantTraceRoute_class, readTrivialCoinvariants_mk] using trace_identity_value
  refine ⟨?_, hl, hr, ?_, ?_⟩
  · exact (coefficientHomologyZeroNatIso ℤ Mat).hom.naturality bundledTrace
  · intro h
    have hv := hl
    rw [h, map_zero] at hv
    exact (by decide : (0 : ℤ) ≠ 2) hv
  · intro h
    have hv := hr
    rw [h, map_zero] at hv
    exact (by decide : (0 : ℤ) ≠ 2) hv

end MathlibExtTest.CoefficientRepresentation
