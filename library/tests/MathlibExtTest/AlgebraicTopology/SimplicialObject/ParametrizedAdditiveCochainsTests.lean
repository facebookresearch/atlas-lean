/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialObject.ParametrizedAdditiveCochains
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Arbitrary-stage additive cochains on the Čech nerve of the terminal map

For the terminal map from the integers, use the edge cochain
`(t, x₀, x₁) ↦ t · (x₁ - x₀)²`. The parameter is not discarded. The cochain
vanishes on the repeated-vertex edge, and its alternating coboundary on
`(0, 1, 2)` is nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped CategoryTheory.AddMonObj Simplicial

namespace AlgebraicTopology.SimplicialCochains

private abbrev Z : Type := ℤ

private instance : AddGrpObj Z where
  zero := ↾(fun _ ↦ 0)
  add := ↾(fun p ↦ p.1 + p.2)
  neg := ↾(fun x ↦ -x)
  zero_add := by
    ext p
    exact zero_add p.2
  add_zero := by
    ext p
    exact add_zero p.1
  add_assoc := by
    ext p
    exact add_assoc p.1.1 p.1.2 p.2
  left_neg := by
    ext x
    exact neg_add_cancel x
  right_neg := by
    ext x
    exact add_neg_cancel x

private instance : IsCommAddMonObj Z where
  add_comm := by
    ext p
    exact add_comm p.2 p.1

private abbrev full : SimplicialObject Type := cechNerveTerminalFrom Z

private abbrev vertex (n : ℕ) (i : Fin (n + 1)) : full _⦋n⦌ ⟶ Z := Pi.π _ i

private def tuplePoint (n : ℕ) (v : Fin (n + 1) → Z) : PUnit ⟶ full _⦋n⦌ :=
  Pi.lift fun i ↦ ↾(fun _ ↦ v i)

private theorem tuplePoint_vertex (n : ℕ) (v : Fin (n + 1) → Z) (i : Fin (n + 1)) :
    vertex n i (tuplePoint n v PUnit.unit) = v i :=
  congrArg (fun f : PUnit ⟶ Z ↦ f PUnit.unit)
    (Pi.lift_comp_π (fun i ↦ ↾(fun _ : PUnit ↦ v i)) i)

private theorem face_vertex {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    full.δ i ≫ vertex n j = vertex (n + 1) (i.succAbove j) :=
  Pi.lift_comp_π (fun j ↦ vertex (n + 1) (i.succAbove j)) j

private theorem degeneracy_vertex {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    full.σ i ≫ vertex (n + 1) j = vertex n (i.predAbove j) :=
  Pi.lift_comp_π (fun j ↦ vertex n (i.predAbove j)) j

private def edgeCochain : Z ⊗ full _⦋1⦌ ⟶ Z :=
  ↾(fun p ↦ p.1 * (vertex 1 1 p.2 - vertex 1 0 p.2) ^ 2)

private theorem edgeCochain_value (t : Z) (v : Fin 2 → Z) :
    edgeCochain (t, tuplePoint 1 v PUnit.unit) = t * (v 1 - v 0) ^ 2 := by
  change t * (vertex 1 1 (tuplePoint 1 v PUnit.unit) -
    vertex 1 0 (tuplePoint 1 v PUnit.unit)) ^ 2 = _
  rw [tuplePoint_vertex, tuplePoint_vertex]

private abbrev pickTwo : PUnit ⟶ Z := ↾(fun _ ↦ 2)

-- Restriction along a chosen parameter value really evaluates the parameter factor.
example :
    (show PUnit ⊗ full _⦋1⦌ ⟶ Z from ((cochainComplex Z full).map pickTwo.op).f 1 edgeCochain)
      (PUnit.unit, tuplePoint 1 (fun i ↦ (i.val : ℤ)) PUnit.unit) = 2 := by
  rw [cochainComplex_map_f_apply]
  change edgeCochain (2, tuplePoint 1 (fun i ↦ (i.val : ℤ)) PUnit.unit) = 2
  rw [edgeCochain_value]
  decide

example : edgeCochain (1, tuplePoint 1 (fun i ↦ (i.val : ℤ)) PUnit.unit) ≠
    edgeCochain (2, tuplePoint 1 (fun i ↦ (i.val : ℤ)) PUnit.unit) := by
  rw [edgeCochain_value, edgeCochain_value]
  decide

-- The nonconstant cochain nevertheless vanishes after the actual codegeneracy.
example : ((cochainObjects Z full).obj (op Z)).σ (n := 0) 0 edgeCochain = 0 := by
  rw [codegeneracy_apply]
  change ((Z ◁ full.σ (n := 0) 0) ≫ edgeCochain) = (0 : Z ⊗ full _⦋0⦌ ⟶ Z)
  ext p
  change p.1 * (vertex 1 1 (full.σ 0 p.2) - vertex 1 0 (full.σ 0 p.2)) ^ 2 = 0
  have h₁ := congrArg (fun f : full _⦋0⦌ ⟶ Z ↦ f p.2)
    (degeneracy_vertex 0 (1 : Fin 2))
  have h₀ := congrArg (fun f : full _⦋0⦌ ⟶ Z ↦ f p.2)
    (degeneracy_vertex 0 (0 : Fin 2))
  change vertex 1 1 (full.σ 0 p.2) = vertex 0 0 p.2 at h₁
  change vertex 1 0 (full.σ 0 p.2) = vertex 0 0 p.2 at h₀
  rw [h₁, h₀, sub_self]
  simp

private def triangle : full _⦋2⦌ := tuplePoint 2 (fun i ↦ (i.val : ℤ)) PUnit.unit

private theorem triangle_face_vertex (i : Fin 3) (j : Fin 2) :
    vertex 1 j (full.δ i triangle) = ((i.succAbove j).val : ℤ) := by
  have h := congrArg (fun f : full _⦋2⦌ ⟶ Z ↦ f triangle) (face_vertex i j)
  change vertex 1 j (full.δ i triangle) = vertex 2 (i.succAbove j) triangle at h
  exact h.trans (tuplePoint_vertex 2 _ _)

-- In degree 1 → 2, the face maps yield 2 · (1 - 4 + 1).
private theorem differential_value : (show Z ⊗ full _⦋2⦌ ⟶ Z from
      ((cochainComplex Z full).obj (op Z)).d 1 2 edgeCochain) (2, triangle) = -4 := by
  have hd := congrArg (fun f : Z ⊗ full _⦋2⦌ ⟶ Z ↦ f (2, triangle))
    (cochainComplex_obj_d_apply Z full Z 1 edgeCochain)
  rw [hd, Fin.sum_univ_three]
  have h₀ : (-1 : ℤ) ^ (0 : Fin 3).val = 1 := by decide
  have h₁ : (-1 : ℤ) ^ (1 : Fin 3).val = -1 := by decide
  have h₂ : (-1 : ℤ) ^ (2 : Fin 3).val = 1 := by decide
  rw [h₀, h₁, h₂, one_zsmul, neg_one_zsmul, one_zsmul]
  change 2 * (vertex 1 1 (full.δ 0 triangle) - vertex 1 0 (full.δ 0 triangle)) ^ 2 +
    -(2 * (vertex 1 1 (full.δ 1 triangle) - vertex 1 0 (full.δ 1 triangle)) ^ 2) +
    2 * (vertex 1 1 (full.δ 2 triangle) - vertex 1 0 (full.δ 2 triangle)) ^ 2 = -4
  rw [triangle_face_vertex, triangle_face_vertex, triangle_face_vertex,
    triangle_face_vertex, triangle_face_vertex, triangle_face_vertex]
  decide

private def restrictThenD : PUnit ⊗ full _⦋2⦌ ⟶ Z :=
  ((cochainComplex Z full).obj (op PUnit)).d 1 2
    (((cochainComplex Z full).map pickTwo.op).f 1 edgeCochain)

private def dThenRestrict : PUnit ⊗ full _⦋2⦌ ⟶ Z :=
  ((cochainComplex Z full).map pickTwo.op).f 2
    (((cochainComplex Z full).obj (op Z)).d 1 2 edgeCochain)

-- Both orders of differential and restriction along the map selecting 2 give the same value.
example : restrictThenD (PUnit.unit, triangle) = -4 ∧
    dThenRestrict (PUnit.unit, triangle) = -4 := by
  have hComm := ((cochainComplex Z full).map pickTwo.op).comm 1 2
  have h : restrictThenD = dThenRestrict := by
    exact congrArg (fun f : ((cochainComplex Z full).obj (op Z)).X 1 ⟶
      ((cochainComplex Z full).obj (op PUnit)).X 2 ↦ f edgeCochain) hComm
  have hValue : dThenRestrict (PUnit.unit, triangle) = -4 := by
    let dc : Z ⊗ full _⦋2⦌ ⟶ Z := ((cochainComplex Z full).obj (op Z)).d 1 2 edgeCochain
    have hEval := congrArg (fun c : PUnit ⊗ full _⦋2⦌ ⟶ Z ↦ c (PUnit.unit, triangle))
      (cochainComplex_map_f_apply Z full Z pickTwo 2 dc)
    change dThenRestrict (PUnit.unit, triangle) = dc (2, triangle) at hEval
    exact hEval.trans differential_value
  exact ⟨by rw [h, hValue], hValue⟩

example : ((cochainComplex Z full).obj (op Z)).d 1 2 ≫
    ((cochainComplex Z full).obj (op Z)).d 2 3 = 0 :=
  HomologicalComplex.d_comp_d ((cochainComplex Z full).obj (op Z)) 1 2 3

end AlgebraicTopology.SimplicialCochains
