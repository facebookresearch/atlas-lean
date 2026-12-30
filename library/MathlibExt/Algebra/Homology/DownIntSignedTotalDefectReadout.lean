/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DownIntSignedTotalRaising
public import Mathlib.Tactic.Abel

/-!
# The two cell components of the signed total homotopy defect

The defect of a signed raising map is the identity minus its native
null-homotopic chain map. When the vertical lift annihilates the horizontal
differential in both orders, its defect has a diagonal term and a term of
bidegree `(1,-1)`. The two vertical signs cancel on the diagonal.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

local notation "dZ" => ComplexShape.down ℤ

variable (M : HomologicalComplex₂ C dZ dZ)
variable
    (s : ∀ p p' q : ℤ, (M.X p).X q ⟶ (M.X p').X q)
    (u₀ : ∀ p q q' : ℤ, (M.X p).X q ⟶ (M.X p).X q')

/-- The same-cell component of the total defect. Both vertical signs have
canceled from this component. -/
def downIntTotalDefectDiagonal (p q : ℤ) : (M.X p).X q ⟶ (M.X p).X q :=
  𝟙 _ -
    (((M.d p (p - 1)).f q ≫ s (p - 1) p q + (M.X p).d q (q - 1) ≫ u₀ p (q - 1) q) +
      (s p (p + 1) q ≫ (M.d (p + 1) p).f q + u₀ p q (q + 1) ≫ (M.X p).d (q + 1) q))

/-- The other component of the total defect retains the vertical sign at
each of its two horizontal positions. -/
def downIntTotalDefectLower (p q : ℤ) : (M.X p).X q ⟶ (M.X (p + 1)).X (q - 1) :=
  -((p.negOnePow • (M.X p).d q (q - 1)) ≫ s p (p + 1) (q - 1) +
    s p (p + 1) q ≫ ((p + 1).negOnePow • (M.X (p + 1)).d q (q - 1)))

variable [M.HasTotal dZ]

/-- The actual chain endomorphism given by the identity minus the native
null-homotopic map of the signed raising map. -/
def downIntTotalContractionDefect : M.total dZ ⟶ M.total dZ :=
  𝟙 _ - Homotopy.nullHomotopicMap' (M.downIntTotalRaising s u₀)

/-- The complement of the defect carries its original signed homotopy. -/
def nullHomotopy_downIntTotalContractionDefect :
    Homotopy (𝟙 (M.total dZ) - M.downIntTotalContractionDefect s u₀) 0 := by
  have heq : 𝟙 (M.total dZ) - M.downIntTotalContractionDefect s u₀ =
      Homotopy.nullHomotopicMap' (M.downIntTotalRaising s u₀) := by
    dsimp only [downIntTotalContractionDefect]
    abel
  exact (Homotopy.ofEq heq).trans (Homotopy.nullHomotopy' (M.downIntTotalRaising s u₀))

@[reassoc]
private theorem comp_units_sign_twice {X Y Z : C} (z : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (z • f) ≫ (z • g) = f ≫ g := by
  rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]

/-- The actual defect has the two stated components on the chosen total
coprojection when the horizontal differential and the lifted vertical
homotopy annihilate each other. -/
theorem ι_downIntTotalContractionDefect
    (h₁ : ∀ p q : ℤ, (M.d p (p - 1)).f q ≫ ((p - 1).negOnePow • u₀ (p - 1) q (q + 1)) = 0)
    (h₂ : ∀ p q : ℤ, (p.negOnePow • u₀ p q (q + 1)) ≫ (M.d p (p - 1)).f (q + 1) = 0)
    (p q n : ℤ) (hn : p + q = n) (hl : (p + 1) + (q - 1) = n) :
    M.ιTotal dZ p q n hn ≫ (M.downIntTotalContractionDefect s u₀).f n =
      M.downIntTotalDefectDiagonal s u₀ p q ≫ M.ιTotal dZ p q n hn +
        M.downIntTotalDefectLower s p q ≫ M.ιTotal dZ (p + 1) (q - 1) n hl := by
  have hN₀ : (dZ).Rel n (n - 1) := ComplexShape.down_mk n (n - 1) (by omega)
  have hN₁ : (dZ).Rel (n + 1) n := ComplexShape.down_mk (n + 1) n rfl
  have hP₀ : (dZ).Rel p (p - 1) := ComplexShape.down_mk p (p - 1) (by omega)
  have hP₁ : (dZ).Rel (p + 1) p := ComplexShape.down_mk (p + 1) p rfl
  have hQ₀ : (dZ).Rel q (q - 1) := ComplexShape.down_mk q (q - 1) (by omega)
  have hQ₁ : (dZ).Rel (q + 1) q := ComplexShape.down_mk (q + 1) q rfl
  have hpu : (p - 1) + (q + 1) = n := by omega
  have hp₀ : (p - 1) + q = n - 1 := by omega
  have hq₀ : p + (q - 1) = n - 1 := by omega
  have hp₁ : (p + 1) + q = n + 1 := by omega
  have hq₁ : p + (q + 1) = n + 1 := by omega
  have hr : (M.downIntTotalContractionDefect s u₀).f n =
      𝟙 ((M.total dZ).X n) -
        ((M.total dZ).d n (n - 1) ≫ M.downIntTotalRaising s u₀ (n - 1) n hN₀ +
          M.downIntTotalRaising s u₀ n (n + 1) hN₁ ≫ (M.total dZ).d (n + 1) n) := by
    rw [downIntTotalContractionDefect, HomologicalComplex.sub_f_apply,
      HomologicalComplex.id_f, Homotopy.nullHomotopicMap'_f hN₁ hN₀]
  have hd := M.ι_downIntTotal_d_assoc p (p - 1) q (q - 1) n (n - 1) hP₀ hQ₀ hn hp₀ hq₀
    (M.downIntTotalRaising s u₀ (n - 1) n hN₀)
  have hu := M.ι_downIntTotalRaising_assoc s u₀ p (p + 1) q (q + 1) n (n + 1)
    rfl rfl hN₁ hn hp₁ hq₁ ((M.total dZ).d (n + 1) n)
  have hph := M.ι_downIntTotalRaising s u₀ (p - 1) p q (q + 1) (n - 1) n
    (by omega) rfl hN₀ hp₀ hn hpu
  have hqh := M.ι_downIntTotalRaising s u₀ p (p + 1) (q - 1) q (n - 1) n
    rfl (by omega) hN₀ hq₀ hl hn
  have hpd := M.ι_downIntTotal_d (p + 1) p q (q - 1) (n + 1) n hP₁ hQ₀ hp₁ hn hl
  have hqd := M.ι_downIntTotal_d p (p - 1) (q + 1) q (n + 1) n hP₀ hQ₁ hq₁ hpu hn
  have hm₁ : (M.d p (p - 1)).f q ≫ ((p - 1).negOnePow • u₀ (p - 1) q (q + 1)) ≫
      M.ιTotal dZ (p - 1) (q + 1) n hpu = 0 := by
    rw [← Category.assoc, h₁ p q, zero_comp]
  have hm₂ : (p.negOnePow • u₀ p q (q + 1)) ≫ (M.d p (p - 1)).f (q + 1) ≫
      M.ιTotal dZ (p - 1) (q + 1) n hpu = 0 := by
    rw [← Category.assoc, h₂ p q, zero_comp]
  rw [hr, Preadditive.comp_sub, Category.comp_id, Preadditive.comp_add, hd, hu]
  simp only [Preadditive.add_comp, Category.assoc, hph, hqh, hpd, hqd,
    Preadditive.comp_add, hm₁, hm₂, add_zero, zero_add, comp_units_sign_twice_assoc,
    downIntTotalDefectDiagonal, downIntTotalDefectLower, Preadditive.sub_comp,
    Preadditive.neg_comp, Category.id_comp] <;> abel

end HomologicalComplex₂
