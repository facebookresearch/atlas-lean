/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSourceResidueForms
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Realizing the native residue as a closed vertex

In degree zero, good truncation retains exactly the cycles. The inverse Dold–Kan counit
followed by the Moore inclusion lifts each such cycle to a vertex with that exact coefficient.
We apply this to the closed residue cochain, not just to its cohomology class.
-/

open CategoryTheory AlgebraicTopology Opposite
open MathlibExt.Algebra.Homology.DoldKanNormalizedCoefficients
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedIsotropicResidues
open MathlibExt.AlgebraicGeometry.DerivedNativeContractionSpaces
open MathlibExt.AlgebraicGeometry.DerivedSourceResidueForms
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.DerivedSourceFibreWanted

universe u

-- A section of normalization: invert the counit, then include the Moore complex.
private theorem exists_normalized_preimage {k : Type u} [CommRing k] (K : GlobalComplex k)
    (w : (K.truncLE' ComplexShape.embeddingDownNat).X 0) :
    ∃ v : (simplicialModule K) _⦋0⦌, ((normalizationMap K).f 0).hom v = w := by
  let X := simplicialModule K
  let e := (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u + 1} k)).counitIso.app
    (K.truncLE' ComplexShape.embeddingDownNat)
  let s := e.inv ≫ inclusionOfMooreComplexMap X
  have hsplit : inclusionOfMooreComplexMap X ≫ DoldKan.PInftyToNormalizedMooreComplex X = 𝟙 _ :=
    (DoldKan.splitMonoInclusionOfMooreComplexMap X).id
  have hs : s ≫ normalizationMap K = 𝟙 _ := by
    change (e.inv ≫ inclusionOfMooreComplexMap X) ≫
      DoldKan.PInftyToNormalizedMooreComplex X ≫ e.hom = _
    rw [Category.assoc, ← Category.assoc (inclusionOfMooreComplexMap X), hsplit,
      Category.id_comp, e.inv_hom_id]
  exact ⟨(s.f 0) w, congrArg (fun f => (f.f 0).hom w) hs⟩

-- At the boundary of good truncation the comparison with the complex is the cycle inclusion.
private theorem exists_zero_vertex {k : Type u} [CommRing k] (K : GlobalComplex k) (z : K.X 0)
    (hz : (K.d 0 1).hom z = 0) :
    ∃ v : (simplicialModule K) _⦋0⦌, (coefficientMap K 0).hom v = z := by
  let hb := (ComplexShape.boundaryLE_embeddingDownNat_iff 0).2 rfl
  let i := K.truncLE'XIsoCycles ComplexShape.embeddingDownNat
    (ComplexShape.embeddingDownNat_f 0) hb
  have hi : K.truncLE'ToX 0 = i.hom ≫ K.iCycles 0 := by
    rw [K.truncLE'ToX_def, K.truncLE'ToRestriction_f_eq_iso_hom_iCycles_iso_inv
      ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f 0) hb]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, i]
    rfl
  let c : (K.sc 0).moduleCatLeftHomologyData.K := ⟨z, by
    change (K.d 0 ((ComplexShape.up ℤ).next 0)).hom z = 0
    rwa [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 by decide)]⟩
  let w := i.inv ((K.sc 0).moduleCatCyclesIso.inv c)
  obtain ⟨v, hv⟩ := exists_normalized_preimage K w
  refine ⟨v, ?_⟩
  change (K.truncLE'ToX 0).hom (((normalizationMap K).f 0).hom v) = z
  rw [hv, hi]
  change (K.iCycles 0) (i.hom (i.inv _)) = z
  rw [ModuleCat.hom_inv_apply]
  exact congrArg (fun f => f.hom c) (K.sc 0).moduleCatCyclesIso_inv_iCycles

private theorem exists_shifted_vertex {k : Type u} [CommRing k] (K : GlobalComplex k)
    (t : ℤ) (z : K.X t)
    (hz : (K.d t (1 + t)).hom z = 0) :
    ∃ v, vertexCoefficient K t v = z := by
  let e := K.shiftFunctorObjXIso t 0 t (by omega)
  have h : ((K⟦t⟧).d 0 1).hom (e.inv z) = 0 := by
    change t.negOnePow • (K.d (0 + t) (1 + t)).hom (e.inv z) = 0
    have hd : (K.d (0 + t) (1 + t)).hom (e.inv z) = 0 :=
      (congrArg (fun f => f.hom z) (K.XIsoOfEq_inv_comp_d (zero_add t) (1 + t))).trans hz
    rw [hd, smul_zero]
  obtain ⟨v, hv⟩ := exists_zero_vertex (K⟦t⟧) (e.inv z) h
  exact ⟨v, (congrArg (fun y => e.hom y) hv).trans (ModuleCat.hom_inv_apply e z)⟩

/-- Realize the exact closed NC cochain h+u-j-s0(left), with the native form degree n-1. -/
public noncomputable def native_residue_closed_vertex {k : Type u} [CommRing k]
    {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
    {NC : NegativeCyclicDiagram D.functor (2 : ℤ)} {X : Prestack k} {F : GlobalNCModel D 2 NC X}
    {n : ℤ} (P : ResiduePaths F n) : ResidueClosedFormSource P := by
  have hz : ((ncComplex F).d (n - 3) (1 + (n - 3))).hom (residueNCcochain P) = 0 := by
    rw [show 1 + (n - 3) = n - 2 by omega]
    exact residueNCcochain_closed P
  let h := exists_shifted_vertex (ncComplex F) (n - 3) (residueNCcochain P) hz
  let e := ((realize k).mapIso (eqToIso (congrArg (fun i : ℤ => (ncComplex F)⟦i⟧)
    (show (n - 1) - 2 = n - 3 by omega)))).app (op ⦋0⦌)
  refine ⟨e.inv h.choose, ?_⟩
  change vertexCoefficient (ncComplex F) (n - 3) (e.hom (e.inv h.choose)) = _
  rw [show e.hom (e.inv h.choose) = h.choose from e.toEquiv.apply_symm_apply _]
  exact h.choose_spec

end WantedExt.AlgebraicGeometry.DerivedSourceFibreWanted
