/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Agreement
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Tactic

/-!
# Agreement with the native general-endpoint mapping-cone map

For cochain complexes over the integers, the native mapOfHomotopy has exactly
the original diagonal maps and the positive correction. Its existing descent
readers identify the arbitrary-shape construction with that actual native map.
The original native mapping cones and their triangle maps are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory CategoryTheory.Limits homotopyCofiber CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {A B A' B' : CochainComplex C ℤ} {φ : A ⟶ B} {ψ : A' ⟶ B'}

/-- The native descent reader retains the original source map and positive homotopy component. -/
lemma native_inl_mapOfHomotopy (s : HomotopySquare φ ψ) (p q : ℤ) (hpq : p + (-1) = q) :
    (CochainComplex.mappingCone.inl φ).v p q hpq ≫
        (CochainComplex.mappingCone.mapOfHomotopy s.homotopy).f q =
      s.left.f p ≫ (CochainComplex.mappingCone.inl ψ).v p q hpq +
        s.homotopy.hom p q ≫ (CochainComplex.mappingCone.inr ψ).f q := by
  rw [CochainComplex.mappingCone.mapOfHomotopy, CochainComplex.mappingCone.inl_v_desc_f] <;>
    simp only [Cochain.add_v, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Cochain.comp_zero_cochain_v] <;> rfl

/-- The native descent reader retains the original target map. -/
lemma native_inr_mapOfHomotopy (s : HomotopySquare φ ψ) (q : ℤ) :
    (CochainComplex.mappingCone.inr φ).f q ≫
        (CochainComplex.mappingCone.mapOfHomotopy s.homotopy).f q =
      s.right.f q ≫ (CochainComplex.mappingCone.inr ψ).f q := by
  rw [CochainComplex.mappingCone.mapOfHomotopy, CochainComplex.mappingCone.inr_f_desc_f] <;> rfl

/-- The arbitrary-shape filled-square construction is the actual native map on integer cochains. -/
lemma map_eq_mapOfHomotopy (s : HomotopySquare φ ψ) :
    s.map = CochainComplex.mappingCone.mapOfHomotopy s.homotopy := by
  apply CofiberSquare.hom_ext φ
  · intro i j hji
    have hpq : i + (-1) = j := by
      have hij := hji
      simp only [ComplexShape.up_Rel] at hij
      omega
    rw [inlX_map_f]
    change s.left.f i ≫ (CochainComplex.mappingCone.inl ψ).v i j hpq +
        s.homotopy.hom i j ≫ (CochainComplex.mappingCone.inr ψ).f j =
      (CochainComplex.mappingCone.inl φ).v i j hpq ≫
        (CochainComplex.mappingCone.mapOfHomotopy s.homotopy).f j
    exact (native_inl_mapOfHomotopy s i j hpq).symm
  · intro j
    rw [inrX_map_f]
    exact (native_inr_mapOfHomotopy s j).symm

/-- The native map for an original commuting square is the existing arbitrary-shape square map. -/
lemma mapOfHomotopy_ofArrow (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    CochainComplex.mappingCone.mapOfHomotopy (Homotopy.ofEq a.w.symm) =
      CofiberSquare.mapSquare φ ψ a := by
  calc
    _ = (ofComm a.left a.right a.w.symm).map :=
      (map_eq_mapOfHomotopy (ofComm a.left a.right a.w.symm)).symm
    _ = _ := map_ofArrow a

end HomologicalComplex.CofiberSquare.HomotopySquare
