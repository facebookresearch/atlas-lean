/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Tactic.Abel

/-!
# Affine intertwining of endomorphisms

In an `R`-linear preadditive category, an actual morphism `φ : X ⟶ Y` can satisfy
`φ ≫ TY = c • (TX ≫ φ) + d • φ`. Subtracting the scalar endomorphism with eigenvalue
`c * r + d` gives an intertwining relation for shifted powers, with factor `c ^ n`.

The scalar type is a semiring. Subtraction takes place in the morphism groups. The
endomorphisms and the morphism are independent, and the scaling scalar can be zero or a
nonunit. No inversion of a scalar or decomposition into eigenspaces is used.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Linear

variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear R C]
  {X Y Z : C}

/-- The affine intertwining equation for an actual morphism and two endomorphisms. -/
def AffineIntertwines (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c d : R) : Prop :=
  φ ≫ TY.asHom = c • (TX.asHom ≫ φ) + d • φ

/-- Identity morphisms intertwine an endomorphism with itself, with parameters `(1, 0)`. -/
theorem affineIntertwines_id (T : End X) :
    AffineIntertwines (𝟙 X) T T (1 : R) 0 := by
  simp [AffineIntertwines]

/-- Zero morphisms satisfy the affine equation for every pair of parameters. -/
theorem affineIntertwines_zero (TX : End X) (TY : End Y) (c d : R) :
    AffineIntertwines (0 : X ⟶ Y) TX TY c d := by
  simp [AffineIntertwines]

/-- The sum of two actual affine intertwiners with the same parameters is an intertwiner. -/
theorem AffineIntertwines.add {φ ψ : X ⟶ Y} {TX : End X} {TY : End Y} {c d : R}
    (hφ : AffineIntertwines φ TX TY c d) (hψ : AffineIntertwines ψ TX TY c d) :
    AffineIntertwines (φ + ψ) TX TY c d := by
  unfold AffineIntertwines at hφ hψ ⊢
  simp only [Preadditive.add_comp, Preadditive.comp_add,
    hφ, hψ, smul_add]
  abel

/-- Differences of affine intertwiners retain their actual difference morphism. -/
theorem AffineIntertwines.sub {φ ψ : X ⟶ Y} {TX : End X} {TY : End Y} {c d : R}
    (hφ : AffineIntertwines φ TX TY c d) (hψ : AffineIntertwines ψ TX TY c d) :
    AffineIntertwines (φ - ψ) TX TY c d := by
  unfold AffineIntertwines at hφ hψ ⊢
  simp only [Preadditive.sub_comp, Preadditive.comp_sub,
    hφ, hψ, smul_sub]
  abel

/-- Composition composes the affine scalar functions in their actual order. -/
theorem AffineIntertwines.comp {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    {TX : End X} {TY : End Y} {TZ : End Z} {c₁ d₁ c₂ d₂ : R}
    (hφ : AffineIntertwines φ TX TY c₁ d₁)
    (hψ : AffineIntertwines ψ TY TZ c₂ d₂) :
    AffineIntertwines (φ ≫ ψ) TX TZ (c₂ * c₁) (c₂ * d₁ + d₂) := by
  unfold AffineIntertwines at hφ hψ ⊢
  calc
    (φ ≫ ψ) ≫ TZ.asHom = φ ≫ (ψ ≫ TZ.asHom) := Category.assoc _ _ _
    _ = φ ≫ (c₂ • (TY.asHom ≫ ψ) + d₂ • ψ) := by rw [hψ]
    _ = c₂ • ((φ ≫ TY.asHom) ≫ ψ) + d₂ • (φ ≫ ψ) := by
      simp only [Preadditive.comp_add, comp_smul, Category.assoc]
    _ = c₂ • ((c₁ • (TX.asHom ≫ φ) + d₁ • φ) ≫ ψ) + d₂ • (φ ≫ ψ) := by
      rw [hφ]
    _ = (c₂ * c₁) • (TX.asHom ≫ (φ ≫ ψ)) + (c₂ * d₁ + d₂) • (φ ≫ ψ) := by
      simp only [Preadditive.add_comp, smul_comp, smul_add, smul_smul, add_smul,
        Category.assoc, add_assoc]

private theorem shift_asHom (T : End X) (r : R) :
    (T - r • 1).asHom = T.asHom - r • 𝟙 X := by
  change (End.linearEquiv (R := R)) (T - r • 1) = _
  rw [map_sub, map_smul]
  rfl

/-- An affine intertwiner shifts the target eigenvalue by its actual affine parameters. -/
theorem AffineIntertwines.shift {φ : X ⟶ Y} {TX : End X} {TY : End Y} {c d : R}
    (h : AffineIntertwines φ TX TY c d) (r : R) :
    φ ≫ (TY - (c * r + d) • 1).asHom =
      c • ((TX - r • 1).asHom ≫ φ) := by
  have hφ : φ ≫ TY.asHom = c • (TX.asHom ≫ φ) + d • φ := h
  rw [shift_asHom, shift_asHom]
  simp only [Preadditive.comp_sub, Preadditive.comp_add, comp_smul, Category.comp_id,
    hφ, Preadditive.sub_comp, smul_comp, Category.id_comp, smul_sub,
    smul_smul, add_smul]
  abel

/-- A scaled intertwining equation propagates to every endomorphism power. -/
theorem comp_pow_of_scaled_intertwining (φ : X ⟶ Y) (TX : End X) (TY : End Y)
    (c : R) (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (n : ℕ) :
    φ ≫ (TY ^ n).asHom = c ^ n • ((TX ^ n).asHom ≫ φ) := by
  induction n with
  | zero => simp
  | succ n hn =>
    calc
      φ ≫ (TY ^ (n + 1)).asHom = φ ≫ ((TY ^ n).asHom ≫ TY.asHom) := by
        rw [pow_succ', End.mul_asHom]
      _ = (φ ≫ (TY ^ n).asHom) ≫ TY.asHom := (Category.assoc _ _ _).symm
      _ = (c ^ n • ((TX ^ n).asHom ≫ φ)) ≫ TY.asHom := by rw [hn]
      _ = c ^ n • ((TX ^ n).asHom ≫ (φ ≫ TY.asHom)) := by
        simp only [smul_comp, Category.assoc]
      _ = c ^ n • ((TX ^ n).asHom ≫ (c • (TX.asHom ≫ φ))) := by rw [h]
      _ = (c ^ n * c) • (((TX ^ n).asHom ≫ TX.asHom) ≫ φ) := by
        simp only [comp_smul, smul_smul, Category.assoc]
      _ = c ^ (n + 1) • ((TX ^ (n + 1)).asHom ≫ φ) := by
        rw [pow_succ c n, pow_succ' TX n, End.mul_asHom]

/-- The full affine law for shifted powers, including zero and nonunit scaling parameters. -/
theorem AffineIntertwines.shift_pow {φ : X ⟶ Y} {TX : End X} {TY : End Y} {c d : R}
    (h : AffineIntertwines φ TX TY c d) (r : R) (n : ℕ) :
    φ ≫ ((TY - (c * r + d) • 1) ^ n).asHom =
      c ^ n • (((TX - r • 1) ^ n).asHom ≫ φ) :=
  comp_pow_of_scaled_intertwining φ (TX - r • 1) (TY - (c * r + d) • 1)
    c (h.shift r) n

/-- Pure scaling is the zero-translation specialization of the affine shifted-power law. -/
theorem shifted_pow_of_scaled_intertwining (φ : X ⟶ Y) (TX : End X) (TY : End Y)
    (c : R) (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (r : R) (n : ℕ) :
    φ ≫ ((TY - (c * r) • 1) ^ n).asHom =
      c ^ n • (((TX - r • 1) ^ n).asHom ≫ φ) := by
  have ha : AffineIntertwines φ TX TY c 0 := by simpa [AffineIntertwines] using h
  simpa using ha.shift_pow r n

end CategoryTheory.Linear
