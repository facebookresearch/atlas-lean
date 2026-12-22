/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.BoundaryClass
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Data.ZMod.Basic

/-! # Tests for relative cell representatives and oriented boundaries -/

open CategoryTheory Limits Opposite HomologicalComplex SSet SSet.stdSimplex Preadditive
open scoped Simplicial

noncomputable section

namespace BoundaryClassTest

private abbrev Z := AddCommGrpCat.of ℤ
private abbrev A := AddCommGrpCat.of (ZMod 5)
private abbrev X (n : ℕ) : SSet.{0} := Δ[n]
private abbrev B (n : ℕ) : SSet.{0} := ∂Δ[n]
private abbrev P (n : ℕ) := (boundary.{0} n).pair

-- The oriented middle edge [0,2] of a triangle has coefficient -1. Read it by its endpoints
-- rather than by the name or index of a facet. Modulo five the coefficient at 1 is four.
example :
    let k (s : B 2 _⦋1⦌) : A ⟶ A := if s.val 0 = 0 ∧ s.val 1 = 2 then 𝟙 A else 0
    let b := orientedBoundaryCycle A 1 ≫ ((B 2).chainComplex A).iCycles 1 ≫ Sigma.desc k
    b (1 : ZMod 5) = 4 := by
  intro k b
  have coord (i : Fin 3) : (B 2).ιChainComplex (R := A) (orientedBoundaryFacet i) ≫ Sigma.desc k =
      k (orientedBoundaryFacet i) := Sigma.ι_comp_desc _ _
  have h₀ : k (orientedBoundaryFacet (0 : Fin 3)) = 0 := by rfl
  have h₁ : k (orientedBoundaryFacet (1 : Fin 3)) = 𝟙 A := by rfl
  have h₂ : k (orientedBoundaryFacet (2 : Fin 3)) = 0 := by rfl
  have hb : b = -(𝟙 A) := by
    change _ ≫ _ ≫ Sigma.desc k = _
    erw [← Category.assoc, orientedBoundaryCycle_chain, sum_comp]
    simp only [zsmul_comp, coord]
    change (∑ i : Fin 3, (-1 : ℤ) ^ i.val • k (orientedBoundaryFacet (n := 1) i)) = -𝟙 A
    rw [Fin.sum_univ_three]
    norm_num [h₀, h₁, h₂]
  rw [hb]
  decide

-- In contrast to positive top boundary homology, the connecting map for an edge is *not*
-- onto ordinary H₀ of the two endpoints. Inclusion of the endpoints has nonzero H₀ map:
-- an endpoint provides a section after projection to a point.
example : ¬ Epi ((P 1).homologyδ Z 1 0) := by
  intro hepi
  let j := (boundary.{0} 1).ι
  let s : X 0 ⟶ B 1 := SSet.const (orientedBoundaryFacet (0 : Fin 2))
  let p : X 1 ⟶ X 0 := SSet.const (objEquiv.symm (𝟙 ⦋0⦌))
  have hj : SSet.homologyMap j Z 0 = 0 := by
    let δ : (P 1).homology Z 1 ⟶ (B 1).homology Z 0 := (P 1).homologyδ Z 1 0 rfl
    have : Epi δ := hepi
    apply (cancel_epi δ).mp
    exact ((P 1).homologyδ_comp Z 1 0 rfl).trans comp_zero.symm
  have hsp : s ≫ j ≫ p = 𝟙 _ := by
    ext n x
    exact stdSimplex.ext _ _ (fun _ => @Subsingleton.elim (Fin 1) inferInstance _ _)
  have hz := congrArg (fun f : X 0 ⟶ X 0 => SSet.homologyMap f Z 0) hsp
  rw [SSet.homologyMap_comp, SSet.homologyMap_comp, hj, zero_comp, comp_zero, SSet.homologyMap_id]
    at hz
  let e := (X 0).homology₀ε Z
  let w := ((X 0).chainComplex Z).liftCycles
    ((X 0).ιChainComplex (objEquiv.symm (𝟙 ⦋0⦌))) 0 (by simp) (by simp) ≫
      ((X 0).chainComplex Z).homologyπ 0
  have hw : w ≫ e = 𝟙 Z := by
    dsimp only [w, e]
    rw [Category.assoc]
    exact (X 0).liftCycles_ιChainComplex_homologyπ_homology₀ε Z _
  have h := congrArg (fun f : (X 0).homology Z 0 ⟶ _ => w ≫ f ≫ e) hz
  rw [zero_comp, comp_zero, Category.id_comp, hw] at h
  have bad : (0 : ℤ) = 1 := ConcreteCategory.congr_hom h (1 : ℤ)
  omega

-- A simplicial endomorphism collapsing the triangle to a vertex sends its top relative class
-- to zero: its representing simplex is in the boundary, not another top generator.
example :
    let a : B 2 _⦋0⦌ := ⟨obj₀Equiv.symm 0, by rw [boundary_obj_eq_univ 0 2]; trivial⟩
    let f : P 2 ⟶ P 2 := SSetPair.homMk (SSet.const a) (SSet.const a.val)
      (by erw [SSet.const_comp])
    SSetPair.homologyMap f A 2 = 0 := by
  intro a f
  let D := (P 2).chainComplex A
  obtain ⟨z, hz, hc⟩ := boundaryPairClassIso_map A f
  let s := objEquiv.symm (𝟙 ⦋2⦌)
  let y : B 2 _⦋2⦌ := (SSet.const (X := X 2) a).app _ s
  have kill : (X 2).ιChainComplex (R := A) y.val ≫ ((P 2).chainComplexπ A).f 2 = 0 := by
    have hy := (B 2).ι_chainComplexMap_f (X 2) (boundary 2).ι A y
    erw [← hy, Category.assoc, (P 2).chainComplex_condition_f A 2, comp_zero]
  have hz' : z ≫ D.iCycles 2 = 0 := hz.trans kill
  have hz0 : z = 0 := (cancel_mono (D.iCycles 2)).mp (hz'.trans (zero_comp.symm))
  apply (cancel_epi (boundaryPairClassIso A 2).hom).mp
  rw [comp_zero, ← hc, hz0, zero_comp]

-- The zero-dimensional cell includes its ordinary H₀ without augmentation. The degenerate
-- 1-simplex above that vertex survives as a relative chain even though its H₁ vanishes.
example : IsZero ((P 0).homology Z 1) ∧ ¬ IsZero (((P 0).chainComplex Z).X 1) := by
  refine ⟨isZero_boundaryPairHomology Z (by decide : 1 ≠ 0), fun hz => ?_⟩
  let q := ((P 0).chainComplexπ Z).f 1
  have : (P 0).left.HasDimensionLT 0 := inferInstanceAs ((boundary.{0} 0 : SSet).HasDimensionLT 0)
  have : IsIso q := inferInstanceAs (IsIso (((P 0).chainComplexπ Z).f 1))
  let s : X 0 _⦋1⦌ := objEquiv.symm (SimplexCategory.σ 0)
  let i := (X 0).ιChainComplex (R := Z) s
  let e : ((X 0).chainComplex Z).X 1 ⟶ Z := Sigma.desc fun _ => 𝟙 Z
  have hi : i = 0 := (cancel_mono q).mp ((hz.eq_zero_of_tgt (i ≫ q)).trans zero_comp.symm)
  have h : i ≫ e = 𝟙 Z := Sigma.ι_comp_desc _ _
  rw [hi, zero_comp] at h
  have bad : (0 : ℤ) = 1 := ConcreteCategory.congr_hom h (1 : ℤ)
  omega

end BoundaryClassTest
