/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CokernelEndomorphismSnake
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Algebra actions on scalar cokernel rows

Every endomorphism of M commutes with an integer scalar endomorphism n·id_M.
Its native cokernel map therefore extends it to an endomorphism of the cokernel
short complex. This construction is a ring homomorphism, with the original
noncommutative multiplication order. The positive native Snake boundary of the
scalar row intertwines these original endomorphisms through their cokernel maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (M : C) (n : ℤ)
local notation "a" => n • 𝟙 M
local notation "S" => cokernelSequence a

/-- An original object endomorphism commutes with every integer scalar endomorphism. -/
theorem scalarEndomorphism_comm (r : End M) : a ≫ r.asHom = r.asHom ≫ a := by
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- An original endomorphism acts on both source terms and by its native cokernel map. -/
def scalarCokernelCoefficient (r : End M) : S ⟶ S where
  τ₁ := r.asHom
  τ₂ := r.asHom
  τ₃ := cokernel.map a a r.asHom r.asHom (scalarEndomorphism_comm M n r)
  comm₁₂ := (scalarEndomorphism_comm M n r).symm
  comm₂₃ := by simp only [cokernel.map, cokernel.π_desc]

/-- The coefficient action on the quotient has the original projection characteristic. -/
@[reassoc] theorem scalarCokernelCoefficient_π (r : End M) :
    cokernel.π a ≫ (scalarCokernelCoefficient M n r).τ₃ =
      r.asHom ≫ cokernel.π a := by
  simp only [scalarCokernelCoefficient, cokernel.map, cokernel.π_desc]

/-- Original endomorphisms act as a unital ring on the entire scalar cokernel row. -/
def scalarCokernelEndRingHom : End M →+* End S where
  toFun r := End.of (scalarCokernelCoefficient M n r)
  map_one' := by
    apply End.ext
    change scalarCokernelCoefficient M n 1 = 𝟙 S
    apply ShortComplex.Hom.ext
    · rfl
    · rfl
    · change cokernel.map a a ((1 : End M).asHom) ((1 : End M).asHom) _ = 𝟙 _
      simp only [End.one_asHom, cokernel.map_id]
  map_mul' r s := by
    apply End.ext
    change scalarCokernelCoefficient M n (r * s) =
      scalarCokernelCoefficient M n s ≫ scalarCokernelCoefficient M n r
    apply ShortComplex.Hom.ext
    · exact End.mul_asHom r s
    · exact End.mul_asHom r s
    · apply (cancel_epi (cokernel.π a)).1
      simp only [ShortComplex.comp_τ₃, Category.assoc,
        scalarCokernelCoefficient_π, scalarCokernelCoefficient_π_assoc, End.mul_asHom]
  map_zero' := by
    apply End.ext
    change scalarCokernelCoefficient M n 0 = 0
    have hz : (0 : End M).asHom = 0 := (End.addEquiv (X := M)).map_zero
    apply ShortComplex.Hom.ext
    · exact hz
    · exact hz
    · simp only [scalarCokernelCoefficient, hz, cokernel.map_zero]
  map_add' r s := by
    apply End.ext
    change scalarCokernelCoefficient M n (r + s) =
      scalarCokernelCoefficient M n r + scalarCokernelCoefficient M n s
    have ha : (r + s).asHom = r.asHom + s.asHom := (End.addEquiv (X := M)).map_add r s
    apply ShortComplex.Hom.ext
    · exact ha
    · exact ha
    · apply (cancel_epi (cokernel.π a)).1
      simp only [ShortComplex.add_τ₃, Preadditive.comp_add,
        scalarCokernelCoefficient_π, ha, Preadditive.add_comp]

/-- The third component retains the original native cokernel map. -/
theorem scalarCokernelEndRingHom_third (r : End M) :
    (scalarCokernelEndRingHom M n r).asHom.τ₃ =
      cokernel.map a a r.asHom r.asHom (scalarEndomorphism_comm M n r) := rfl

variable [Mono a]

/-- The primitive coefficient action commutes with the actual scalar-row self-action. -/
theorem scalarCokernelCoefficient_self_square (r : End M) :
    scalarCokernelCoefficient M n r ≫ cokernelSelfSnakeMorphism a =
      cokernelSelfSnakeMorphism a ≫ scalarCokernelCoefficient M n r := by
  apply ShortComplex.Hom.ext
  · exact (scalarEndomorphism_comm M n r).symm
  · exact (scalarEndomorphism_comm M n r).symm
  · simp only [ShortComplex.comp_τ₃, scalarCokernelCoefficient,
      cokernelSelfSnakeMorphism, Limits.comp_zero, Limits.zero_comp]

/-- The positive scalar-row boundary respects the original endomorphism's cokernel map. -/
@[reassoc] theorem scalarCokernelBoundary_coefficient (r : End M) :
    cokernelSelfSnakeBoundary a ≫ (scalarCokernelCoefficient M n r).τ₃ =
      kernel.map ((cokernelSelfSnakeMorphism a).τ₃) ((cokernelSelfSnakeMorphism a).τ₃)
        ((scalarCokernelCoefficient M n r).τ₃) ((scalarCokernelCoefficient M n r).τ₃)
        (by simp) ≫ cokernelSelfSnakeBoundary a :=
  cokernelSelfSnakeBoundary_naturality a a r.asHom (scalarEndomorphism_comm M n r)

end CategoryTheory.ShortComplex
