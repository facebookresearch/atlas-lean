/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceCoefficientNaturality
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Native product comparison and finite sparse Roos maps

The original native `piComparison` carries product restriction and the finite
transported-defect map through an additive functor. Neither comparison is
asserted to be an isomorphism. The limit square uses the native `limit.post`
map and requires only existence of the displayed actual limits.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v uD vD

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    (H : C ⥤ D) [H.Additive]

/-- **Native comparison commutes with original product restriction.**
For an index functor $e$ and tower $A$, the native product comparison
$\beta_A:H(P_A)\to P_{AH}$ satisfies
$H(R_e^A);\beta_{eA}=\beta_A;R_e^{AH}$.
The object and morphism universes of $C,D$ are independent.

Source: derived here.
-/
@[reassoc]
theorem piComparison_productRestriction (e : ℕᵒᵖ ⥤ ℕᵒᵖ) (A : ℕᵒᵖ ⥤ C) :
    H.map (productRestriction e A) ≫
        piComparison H (fun n : ℕ => (e ⋙ A).obj (op n)) =
      piComparison H (fun n : ℕ => A.obj (op n)) ≫ productRestriction e (A ⋙ H) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, productRestriction_π,
    ← H.map_comp]

/-- **Native comparison retains an original transported coordinate.**
For the tower $A$ and $a\le b$, the same native $\beta_A$ satisfies
$\beta_A;x^{AH}_{a,b}=H(x^A_{a,b})$. The transport uses $H(t^A_{a,b})$.

Source: derived here.
-/
@[reassoc]
theorem piComparison_transportedCoordinate (A : ℕᵒᵖ ⥤ C) (a b : ℕ) (h : a ≤ b) :
    piComparison H (fun n : ℕ => A.obj (op n)) ≫ transportedCoordinate (A ⋙ H) a b h =
      H.map (transportedCoordinate A a b h) := by
  rw [transportedCoordinate, ← Category.assoc, piComparison_comp_π]
  exact (H.map_comp (Pi.π (fun n : ℕ => A.obj (op n)) b) (bonding A a b h)).symm

/-- **Additive functors preserve the finite transported interval sum.**
For $A,a,k$, $\beta_A;S^{AH}_{a,k}=H(S^A_{a,k})$.
Only finite sums are transported; no countable-product preservation is asserted.

Source: derived here.
-/
@[reassoc]
theorem piComparison_intervalSum (A : ℕᵒᵖ ⥤ C) (a k : ℕ) :
    piComparison H (fun n : ℕ => A.obj (op n)) ≫ intervalSum (A ⋙ H) a k =
      H.map (intervalSum A a k) := by
  rw [intervalSum, intervalSum, Preadditive.comp_sum, H.map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact piComparison_transportedCoordinate H A a (a + j) (Nat.le_add_right a j)

/-- **Native comparison commutes with the finite-defect level.**
For monotone $r$ and the original tower $A$,
$H(Q_r^A);\beta_{rA}=\beta_A;Q_r^{AH}$.
This is the actual sparse Roos second-level square, without an assumed comparison isomorphism.

Source: derived here.
-/
@[reassoc]
theorem piComparison_defectRestriction (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) :
    H.map (defectRestriction r hr A) ≫
        piComparison H (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) =
      piComparison H (fun n : ℕ => A.obj (op n)) ≫ defectRestriction r hr (A ⋙ H) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, defectRestriction_π,
    ← H.map_comp]
  exact (piComparison_intervalSum H A (r n) (r (n + 1) - r n)).symm

/-- **Native actual-limit comparison commutes with subsequence restriction.**
For $e,A,H$, assume the limits of $A,eA,AH,eAH$ exist. Then
$H(\operatorname{pre}_e^A);\operatorname{post}_H^{eA}
=\operatorname{post}_H^A;\operatorname{pre}_e^{AH}$.
No preservation or exactness of an infinite limit is assumed.

Source: derived here.
-/
@[reassoc]
theorem limitPost_restriction (e : ℕᵒᵖ ⥤ ℕᵒᵖ) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (e ⋙ A)] [HasLimit (A ⋙ H)] [HasLimit ((e ⋙ A) ⋙ H)] :
    H.map (limit.pre A e) ≫ limit.post (e ⋙ A) H =
      limit.post A H ≫ limit.pre (A ⋙ H) e :=
  limit.pre_post e A H

end CategoryTheory.Limits.SequentialSubsequence
