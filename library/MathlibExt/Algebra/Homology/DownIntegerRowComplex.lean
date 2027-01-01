/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.Opposite
public meta import Lean.Elab.Tactic.Omega

/-!
# A horizontal row in total integer degree

At resolution degree p, the actual horizontal object of total degree n is
(K.X (n-p)).X p. Its differential is the horizontal component of K. The
native downward relation proves the translated shape without any bound
on the original horizontal degree.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))

noncomputable def downIntegerRowComplex (p : ℤ) : ChainComplex C ℤ where
  X n := (K.X (n - p)).X p
  d n m := (K.d (n - p) (m - p)).f p
  shape n m hnm := by
    have h : ¬ (ComplexShape.down ℤ).Rel (n - p) (m - p) := by
      intro hrel
      apply hnm
      change m + 1 = n
      change (m - p) + 1 = n - p at hrel
      omega
    rw [K.shape (n - p) (m - p) h]
    rfl
  d_comp_d' n m l _ _ := by
    change ((K.d (n - p) (m - p) ≫ K.d (m - p) (l - p)).f p) = 0
    rw [K.d_comp_d (n - p) (m - p) (l - p)]
    rfl

noncomputable def productIntegerRowComplex
    {D : Type*} [Category* D] [Abelian D]
    (L : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : HomologicalComplex D (ComplexShape.down ℤ).symm :=
  (L.downIntegerRowComplex p).unop

end HomologicalComplex₂
