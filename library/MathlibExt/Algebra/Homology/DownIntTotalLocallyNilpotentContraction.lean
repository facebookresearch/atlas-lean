/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import MathlibExt.Algebra.Homology.CofanLoweringPowers
public import MathlibExt.Algebra.Homology.HomologicalComplex.LocallyNilpotentContraction
public import MathlibExt.Algebra.Homology.TensorSignsDownInt

/-!
# A locally nilpotent defect on the signed integer total

For the existing signed total of an integer bicomplex, a tentative contraction
can leave a defect in the same bidegree and in the bidegree shifted by
`(1,-1)`. A cube-zero diagonal and zero terms in negative resolution degree
give a power bound on each original total coprojection. This corrects the
tentative null-homotopy on that total using its chosen coproducts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

local notation "cZ" => ComplexShape.down ℤ

variable (M : HomologicalComplex₂ C cZ cZ) [M.HasTotal cZ]

/-- Moving one step up horizontally and down vertically retains the total degree. -/
theorem downIntTotalShiftedFiber_eq {p q n : ℤ}
    (h : ComplexShape.π cZ cZ cZ (p, q) = n) :
    ComplexShape.π cZ cZ cZ (p + 1, q - 1) = n := by
  change p + q = n at h
  change (p + 1) + (q - 1) = n
  omega

/-- Correct a tentative null-homotopy on the literal signed total. The
component hypothesis identifies both terms on each native total coprojection. -/
def homotopyTotalIdZeroOfDiagonalCube_and_lower
    (e : M.total cZ ⟶ M.total cZ) (h : Homotopy (𝟙 (M.total cZ) - e) 0)
    (hBelow : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
    (a : ∀ p q : ℤ, (M.X p).X q ⟶ (M.X p).X q)
    (b : ∀ p q : ℤ, (M.X p).X q ⟶ (M.X (p + 1)).X (q - 1))
    (hCube : ∀ p q, a p q ≫ a p q ≫ a p q = 0)
    (hRead : ∀ p q n (hpq : ComplexShape.π cZ cZ cZ (p, q) = n),
      M.ιTotal cZ p q n hpq ≫ e.f n =
        a p q ≫ M.ιTotal cZ p q n hpq +
        b p q ≫ M.ιTotal cZ (p + 1) (q - 1) n (downIntTotalShiftedFiber_eq hpq)) :
    Homotopy (𝟙 (M.total cZ)) 0 := by
  let T : ChainComplex C ℤ := M.total cZ
  let π : ℤ × ℤ → ℤ := ComplexShape.π cZ cZ cZ
  let I (n : ℤ) := π ⁻¹' {n}
  let V (n : ℤ) : I n → C := M.toGradedObject.mapObjFun π n
  let inc (n : ℤ) (i : I n) : V n i ⟶ T.X n := M.ιTotal cZ i.val.1 i.val.2 n i.property
  let deg (n : ℤ) (i : I n) : ℤ := i.val.2
  let lower (n : ℤ) (i : I n) : I n :=
    ⟨(i.val.1 + 1, i.val.2 - 1), downIntTotalShiftedFiber_eq i.property⟩
  let A (n : ℤ) (i : I n) : V n i ⟶ V n i := a i.val.1 i.val.2
  let B (n : ℤ) (i : I n) : V n i ⟶ V n (lower n i) := b i.val.1 i.val.2
  let c (n : ℤ) : Cofan (V n) := Cofan.mk (T.X n) (inc n)
  have hc (n : ℤ) : IsColimit (c n) :=
    GradedObject.isColimitCofanMapObj M.toGradedObject π n
  have hread (n : ℤ) (i : I n) :
      (c n).inj i ≫ (End.of (e.f n)).asHom =
        A n i ≫ (c n).inj i + B n i ≫ (c n).inj (lower n i) :=
    hRead i.val.1 i.val.2 n i.property
  refine HomologicalComplex.homotopyIdZeroOfLocallyNilpotentDefect e h inc hc ?_ ?_
  · intro n i
    exact Cofan.inj_comp_hasTwoTermSupport (c n) (End.of (e.f n)) (A n i) (B n i) (hread n i)
  · intro n i
    refine ⟨3 * ((deg n i).toNat + 1), ?_⟩
    exact Cofan.inj_comp_pow_eq_zero_of_diagonalCube_and_lower
      (c n) (End.of (e.f n)) (deg n) (lower n) (fun _ => rfl)
      (fun j hj => hBelow j.val.1 j.val.2 hj) (A n) (B n)
      (fun j => hCube j.val.1 j.val.2) (hread n) i

end HomologicalComplex₂
