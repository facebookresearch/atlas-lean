/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceFiniteRoos
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Actual constant-tower readers of sparse finite Roos comparisons

The original diagonal into a constant tower's product reads as the identity at
every selected level. The finite-defect level reads the number of skipped
steps. These equations distinguish degree-zero restriction from the genuine
finite-sum degree-one map before choosing a concrete coefficient category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original diagonal into a constant-tower product.**
For $X\in C$, let $A_X$ be the native constant inverse tower with all
transitions equal to $\mathrm{id}_X$. The map $\Delta_X:X\to P_{A_X}$
is the product lift of the original identity on every factor.

Source: derived here.
-/
def constantDiagonal (X : C) : X ⟶ sequentialProduct ((Functor.const ℕᵒᵖ).obj X) :=
  Pi.lift (fun _ => 𝟙 X)

/-- **Original diagonal coordinate.**
For $X\in C$ and $n\in\mathbb N$, $\Delta_X;\pi_n=\mathrm{id}_X$.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem constantDiagonal_π (X : C) (n : ℕ) :
    constantDiagonal X ≫ Pi.π (fun n : ℕ => ((Functor.const ℕᵒᵖ).obj X).obj (op n)) n =
      𝟙 X := by
  exact Pi.lift_comp_π _ _

/-- **Original constant diagonal and transported coordinate.**
For $X\in C$ and $a\le b$, $\Delta_X;x_{a,b}=\mathrm{id}_X$.
The original constant-tower bonding map is the identity.

Source: derived here.
-/
@[reassoc]
theorem constantDiagonal_transportedCoordinate (X : C) (a b : ℕ) (h : a ≤ b) :
    constantDiagonal X ≫ transportedCoordinate ((Functor.const ℕᵒᵖ).obj X) a b h =
      𝟙 X := by
  rw [transportedCoordinate, ← Category.assoc, constantDiagonal_π]
  simp only [bonding, Functor.const_obj_map, Category.id_comp]

/-- **Constant diagonal reads the length of a finite interval.**
For $X\in C$ and $a,k\in\mathbb N$,
$\Delta_X;S_{a,k}=k\,\mathrm{id}_X$ in the additive group of endomorphisms of $X$.

Source: derived here.
-/
@[reassoc]
theorem constantDiagonal_intervalSum (X : C) (a k : ℕ) :
    constantDiagonal X ≫ intervalSum ((Functor.const ℕᵒᵖ).obj X) a k = k • 𝟙 X := by
  rw [intervalSum, Preadditive.comp_sum]
  simp only [constantDiagonal_transportedCoordinate, Finset.sum_const,
    Finset.card_range]

/-- **Constant diagonal and selected product coordinate.**
For monotone $r$, $X\in C$ and $n\in\mathbb N$,
$\Delta_X;R_r;\pi_n=\mathrm{id}_X$ on the native constant tower.

Source: derived here.
-/
@[reassoc]
theorem constantDiagonal_productRestriction (r : ℕ → ℕ) (hr : Monotone r)
    (X : C) (n : ℕ) :
    constantDiagonal X ≫ productRestriction hr.functor.op ((Functor.const ℕᵒᵖ).obj X) ≫
      Pi.π (fun n : ℕ =>
        (hr.functor.op ⋙ (Functor.const ℕᵒᵖ).obj X).obj (op n)) n = 𝟙 X := by
  rw [← Category.assoc, productRestriction_π, constantDiagonal_π]

/-- **Constant diagonal and the genuine finite-defect coordinate.**
For monotone $r$, $X\in C$ and $n\in\mathbb N$,
$\Delta_X;Q_r;\pi_n=(r(n+1)-r(n))\,\mathrm{id}_X$.
Thus a skipped interval of length greater than one gives a different reader
from ordinary product restriction whenever that scalar acts nontrivially on $X$.

Source: derived here.
-/
@[reassoc]
theorem constantDiagonal_defectRestriction (r : ℕ → ℕ) (hr : Monotone r)
    (X : C) (n : ℕ) :
    constantDiagonal X ≫ defectRestriction r hr ((Functor.const ℕᵒᵖ).obj X) ≫
      Pi.π (fun n : ℕ =>
        (hr.functor.op ⋙ (Functor.const ℕᵒᵖ).obj X).obj (op n)) n =
      (r (n + 1) - r n) • 𝟙 X := by
  rw [← Category.assoc, defectRestriction_π, constantDiagonal_intervalSum]

end CategoryTheory.Limits.SequentialSubsequence
