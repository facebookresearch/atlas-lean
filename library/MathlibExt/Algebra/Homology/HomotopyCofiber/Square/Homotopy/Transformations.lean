/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Coefficients
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Transformations

/-!
# Coefficient-natural cubes of original filled cofiber squares

The existing coefficient-transformation maps commute with every filled-square
cofiber map. Naturality on the original homotopy component supplies the mixed
face of the cube. The same equations paste along original filled squares and
along original coefficient transformations, retaining both ordered paths.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {A₀ B₀ A₁ B₁ A₂ B₂ : HomologicalComplex C c}
  {φ₀ : A₀ ⟶ B₀} {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂}
  [HasHomotopyCofiber φ₀] [HasHomotopyCofiber φ₁]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

attribute [local instance] CofiberSquare.mappedCofiberData

/-- Naturality on both original maps and the original correction closes the actual cofiber cube. -/
lemma coefficientCube (s : HomotopySquare φ₀ φ₁) (σ : F ⟶ G) :
    (s.mapCoefficients F).map ≫ transformationMap σ φ₁ =
      transformationMap σ φ₀ ≫ (s.mapCoefficients G).map := by
  apply CofiberSquare.hom_ext ((F.mapHomologicalComplex c).map φ₀)
  · intro i j hji
    have hlF : mappedInlX F φ₀ i j hji ≫ (s.mapCoefficients F).map.f j =
        F.map (s.left.f i) ≫ mappedInlX F φ₁ i j hji +
          F.map (s.homotopy.hom i j) ≫ mappedInrX F φ₁ j := by
      simpa only [mapCoefficients_left, mapCoefficients_hom] using
        inlX_map_f (s.mapCoefficients F) i j hji
    have hlG : mappedInlX G φ₀ i j hji ≫ (s.mapCoefficients G).map.f j =
        G.map (s.left.f i) ≫ mappedInlX G φ₁ i j hji +
          G.map (s.homotopy.hom i j) ≫ mappedInrX G φ₁ j := by
      simpa only [mapCoefficients_left, mapCoefficients_hom] using
        inlX_map_f (s.mapCoefficients G) i j hji
    change mappedInlX F φ₀ i j hji ≫
        ((s.mapCoefficients F).map.f j ≫ (transformationMap σ φ₁).f j) =
      mappedInlX F φ₀ i j hji ≫
        ((transformationMap σ φ₀).f j ≫ (s.mapCoefficients G).map.f j)
    calc
      _ = (F.map (s.left.f i) ≫ mappedInlX F φ₁ i j hji +
          F.map (s.homotopy.hom i j) ≫ mappedInrX F φ₁ j) ≫
            (transformationMap σ φ₁).f j :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun f => f ≫ (transformationMap σ φ₁).f j) hlF)
      _ = (F.map (s.left.f i) ≫ σ.app (A₁.X i)) ≫ mappedInlX G φ₁ i j hji +
          (F.map (s.homotopy.hom i j) ≫ σ.app (B₁.X j)) ≫ mappedInrX G φ₁ j := by
        simp only [Preadditive.add_comp, Category.assoc,
          mappedInlX_transformationMap, mappedInrX_transformationMap]
      _ = σ.app (A₀.X i) ≫
          (G.map (s.left.f i) ≫ mappedInlX G φ₁ i j hji +
            G.map (s.homotopy.hom i j) ≫ mappedInrX G φ₁ j) := by
        rw [σ.naturality (s.left.f i), σ.naturality (s.homotopy.hom i j)]
        simp only [Preadditive.comp_add, Category.assoc]
      _ = σ.app (A₀.X i) ≫
          (mappedInlX G φ₀ i j hji ≫ (s.mapCoefficients G).map.f j) :=
        congrArg (fun f => σ.app (A₀.X i) ≫ f) hlG.symm
      _ = (mappedInlX F φ₀ i j hji ≫ (transformationMap σ φ₀).f j) ≫
          (s.mapCoefficients G).map.f j :=
        (Category.assoc _ _ _).symm.trans (congrArg
          (fun f => f ≫ (s.mapCoefficients G).map.f j)
          (mappedInlX_transformationMap σ φ₀ i j hji).symm)
      _ = _ := Category.assoc _ _ _
  · intro j
    have hrF : mappedInrX F φ₀ j ≫ (s.mapCoefficients F).map.f j =
        F.map (s.right.f j) ≫ mappedInrX F φ₁ j := by
      simpa only [mapCoefficients_right] using inrX_map_f (s.mapCoefficients F) j
    have hrG : mappedInrX G φ₀ j ≫ (s.mapCoefficients G).map.f j =
        G.map (s.right.f j) ≫ mappedInrX G φ₁ j := by
      simpa only [mapCoefficients_right] using inrX_map_f (s.mapCoefficients G) j
    change mappedInrX F φ₀ j ≫
        ((s.mapCoefficients F).map.f j ≫ (transformationMap σ φ₁).f j) =
      mappedInrX F φ₀ j ≫
        ((transformationMap σ φ₀).f j ≫ (s.mapCoefficients G).map.f j)
    calc
      _ = (F.map (s.right.f j) ≫ mappedInrX F φ₁ j) ≫
          (transformationMap σ φ₁).f j :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun f => f ≫ (transformationMap σ φ₁).f j) hrF)
      _ = (F.map (s.right.f j) ≫ σ.app (B₁.X j)) ≫ mappedInrX G φ₁ j := by
        simp only [Category.assoc, mappedInrX_transformationMap]
      _ = σ.app (B₀.X j) ≫
          (G.map (s.right.f j) ≫ mappedInrX G φ₁ j) := by
        rw [σ.naturality (s.right.f j)]
        exact Category.assoc _ _ _
      _ = σ.app (B₀.X j) ≫
          (mappedInrX G φ₀ j ≫ (s.mapCoefficients G).map.f j) :=
        congrArg (fun f => σ.app (B₀.X j) ≫ f) hrG.symm
      _ = (mappedInrX F φ₀ j ≫ (transformationMap σ φ₀).f j) ≫
          (s.mapCoefficients G).map.f j :=
        (Category.assoc _ _ _).symm.trans (congrArg
          (fun f => f ≫ (s.mapCoefficients G).map.f j)
          (mappedInrX_transformationMap σ φ₀ j).symm)
      _ = _ := Category.assoc _ _ _

/-- Two original filled squares paste their coefficient-natural cofiber cubes. -/
lemma coefficientCube_square_pasting [HasHomotopyCofiber φ₂]
    (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) (σ : F ⟶ G) :
    (s.mapCoefficients F).map ≫ (t.mapCoefficients F).map ≫ transformationMap σ φ₂ =
      transformationMap σ φ₀ ≫ (s.mapCoefficients G).map ≫ (t.mapCoefficients G).map := by
  calc
    _ = (s.mapCoefficients F).map ≫
        (transformationMap σ φ₁ ≫ (t.mapCoefficients G).map) :=
      congrArg (fun f => (s.mapCoefficients F).map ≫ f) (coefficientCube t σ)
    _ = ((s.mapCoefficients F).map ≫ transformationMap σ φ₁) ≫
        (t.mapCoefficients G).map := (Category.assoc _ _ _).symm
    _ = (transformationMap σ φ₀ ≫ (s.mapCoefficients G).map) ≫
        (t.mapCoefficients G).map :=
      congrArg (fun f => f ≫ (t.mapCoefficients G).map) (coefficientCube s σ)
    _ = _ := Category.assoc _ _ _

/-- Two original coefficient transformations paste their cofiber cubes along the same fill. -/
lemma coefficientCube_coefficient_pasting (s : HomotopySquare φ₀ φ₁)
    (σ : F ⟶ G) (τ : G ⟶ H) :
    (s.mapCoefficients F).map ≫ transformationMap σ φ₁ ≫ transformationMap τ φ₁ =
      transformationMap σ φ₀ ≫ transformationMap τ φ₀ ≫ (s.mapCoefficients H).map := by
  calc
    _ = ((s.mapCoefficients F).map ≫ transformationMap σ φ₁) ≫
        transformationMap τ φ₁ := (Category.assoc _ _ _).symm
    _ = (transformationMap σ φ₀ ≫ (s.mapCoefficients G).map) ≫
        transformationMap τ φ₁ :=
      congrArg (fun f => f ≫ transformationMap τ φ₁) (coefficientCube s σ)
    _ = transformationMap σ φ₀ ≫
        ((s.mapCoefficients G).map ≫ transformationMap τ φ₁) := Category.assoc _ _ _
    _ = _ := congrArg (fun f => transformationMap σ φ₀ ≫ f) (coefficientCube s τ)

/-- The two ordered directions of a pasted coefficient cube retain all four original maps. -/
lemma coefficientCube_two_directions [HasHomotopyCofiber φ₂]
    (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) (σ : F ⟶ G) (τ : G ⟶ H) :
    (s.mapCoefficients F).map ≫ (t.mapCoefficients F).map ≫
        transformationMap σ φ₂ ≫ transformationMap τ φ₂ =
      transformationMap σ φ₀ ≫ transformationMap τ φ₀ ≫
        (s.mapCoefficients H).map ≫ (t.mapCoefficients H).map := by
  calc
    _ = ((s.mapCoefficients F).map ≫ (t.mapCoefficients F).map ≫
        transformationMap σ φ₂) ≫ transformationMap τ φ₂ := by
      simp only [Category.assoc]
    _ = (transformationMap σ φ₀ ≫ (s.mapCoefficients G).map ≫
        (t.mapCoefficients G).map) ≫ transformationMap τ φ₂ :=
      congrArg (fun f => f ≫ transformationMap τ φ₂) (coefficientCube_square_pasting s t σ)
    _ = transformationMap σ φ₀ ≫
        ((s.mapCoefficients G).map ≫ (t.mapCoefficients G).map ≫
          transformationMap τ φ₂) := by simp only [Category.assoc]
    _ = transformationMap σ φ₀ ≫
        (transformationMap τ φ₀ ≫ (s.mapCoefficients H).map ≫
          (t.mapCoefficients H).map) :=
      congrArg (fun f => transformationMap σ φ₀ ≫ f) (coefficientCube_square_pasting s t τ)
    _ = _ := by simp only [Category.assoc]

end HomologicalComplex.CofiberSquare.HomotopySquare
