/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Homotopy
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Lean.Elab.Tactic.Omega

/-!
# Signed raising maps on the integer total

A pair of degree-raising maps on the cells defines a map on each chosen
total coproduct. The vertical map carries the same sign as the vertical
differential. The coprojection formulas use the native total and its native
horizontal and vertical differentials.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

local notation "dZ" => ComplexShape.down ℤ

variable (M : HomologicalComplex₂ C dZ dZ) [M.HasTotal dZ]

/-- The unsigned cell maps give the degree-raising map with the native
resolution sign on its vertical term. -/
def downIntTotalRaising
    (s : ∀ p p' q : ℤ, (M.X p).X q ⟶ (M.X p').X q)
    (u : ∀ p q q' : ℤ, (M.X p).X q ⟶ (M.X p).X q')
    (n m : ℤ) (hnm : (dZ).Rel m n) :
    (M.total dZ).X n ⟶ (M.total dZ).X m :=
  M.totalDesc (c₁₂ := dZ) fun p q hpq =>
    s p (p + 1) q ≫ M.ιTotal dZ (p + 1) q m (by
      change p + q = n at hpq
      change n + 1 = m at hnm
      change (p + 1) + q = m
      omega) +
    (p.negOnePow • u p q (q + 1)) ≫ M.ιTotal dZ p (q + 1) m (by
      change p + q = n at hpq
      change n + 1 = m at hnm
      change p + (q + 1) = m
      omega)

/-- The signed raising map on the native coprojection, with arbitrary
names for the two adjacent coordinates. -/
@[reassoc]
theorem ι_downIntTotalRaising
    (s : ∀ p p' q : ℤ, (M.X p).X q ⟶ (M.X p').X q)
    (u : ∀ p q q' : ℤ, (M.X p).X q ⟶ (M.X p).X q')
    (p p' q q' n m : ℤ) (hp : p + 1 = p') (hq : q + 1 = q')
    (hnm : (dZ).Rel m n)
    (h : ComplexShape.π dZ dZ dZ (p, q) = n)
    (hh : ComplexShape.π dZ dZ dZ (p', q) = m)
    (hv : ComplexShape.π dZ dZ dZ (p, q') = m) :
    M.ιTotal dZ p q n h ≫ M.downIntTotalRaising s u n m hnm =
      s p p' q ≫ M.ιTotal dZ p' q m hh +
        (p.negOnePow • u p q q') ≫ M.ιTotal dZ p q' m hv := by
  subst p'
  subst q'
  exact M.ι_totalDesc _ p q h

/-- The native differential on the integer total coprojection, with its
original resolution sign. -/
@[reassoc]
theorem ι_downIntTotal_d
    (p p' q q' n m : ℤ) (hp : (dZ).Rel p p') (hq : (dZ).Rel q q')
    (h : ComplexShape.π dZ dZ dZ (p, q) = n)
    (hh : ComplexShape.π dZ dZ dZ (p', q) = m)
    (hv : ComplexShape.π dZ dZ dZ (p, q') = m) :
    M.ιTotal dZ p q n h ≫ (M.total dZ).d n m =
      (M.d p p').f q ≫ M.ιTotal dZ p' q m hh +
        (p.negOnePow • (M.X p).d q q') ≫ M.ιTotal dZ p q' m hv := by
  change M.ιTotal dZ p q n h ≫ (M.D₁ dZ n m + M.D₂ dZ n m) = _
  rw [Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁ (K := M) (c₁₂ := dZ) n m p q h,
    HomologicalComplex₂.ι_D₂ (K := M) (c₁₂ := dZ) n m p q h,
    HomologicalComplex₂.d₁_eq (K := M) (c₁₂ := dZ) hp q m hh,
    HomologicalComplex₂.d₂_eq (K := M) (c₁₂ := dZ) p hq m hv]
  have hs : ComplexShape.ε₁ dZ dZ dZ (p, q) = 1 := rfl
  have ht : ComplexShape.ε₂ dZ dZ dZ (p, q) = p.negOnePow := rfl
  rw [hs, ht, one_smul, Linear.units_smul_comp]

end HomologicalComplex₂
