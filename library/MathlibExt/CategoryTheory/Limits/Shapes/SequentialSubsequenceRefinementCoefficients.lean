/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementAgreement
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceConstantReaders

/-!
# Coefficient naturality and constant readers of the actual refinement homotopy

Arbitrary original tower coefficients commute with the refinement morphism,
finite interval map and signed homotopy. The original diagonal into a constant
tower reads the negative refinement-interval length. No invertibility,
monicity or exactness condition is imposed on those coefficient morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original tower coefficients commute with the refinement morphism.**
For $\alpha:A\Rightarrow B$ and monotone $r\le s$,
$s^*\alpha;\beta^B_{s,r}=\beta^A_{s,r};r^*\alpha$.
The original coefficient naturality is evaluated at the actual bonding map.

Source: derived here.
-/
theorem towerRefinement_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    Functor.whiskerLeft hs.functor.op α ≫ towerRefinement B r s hr hs h =
      towerRefinement A r s hr hs h ≫ Functor.whiskerLeft hr.functor.op α := by
  apply NatTrans.ext
  funext n
  exact (α.naturality (homOfLE (h n.unop)).op).symm

/-- **Finite refinement interval is natural in arbitrary coefficients.**
For $\alpha:A\Rightarrow B$ and monotone $r\le s$,
$P(\alpha);J^B_{r,s}=J^A_{r,s};P(r^*\alpha)$.
The same actual finite intervals and transported coordinates occur on both sides.

Source: derived here.
-/
@[reassoc]
theorem refinementIntervalMap_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    sequentialProductMap α ≫ refinementIntervalMap B r s hr hs h =
      refinementIntervalMap A r s hr hs h ≫
        sequentialProductMap (Functor.whiskerLeft hr.functor.op α) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, refinementIntervalMap_π, sequentialProductMap_π,
    refinementIntervalMap_π_assoc, Functor.whiskerLeft_app]
  exact intervalSum_naturality α (r n) (s n - r n)

/-- **Signed actual homotopy is natural in arbitrary coefficients.**
For $\alpha:A\Rightarrow B$ and monotone $r\le s$,
$P(\alpha);H^B_{s,r}=H^A_{s,r};P(r^*\alpha)$.
The sign and the original source/target products are retained.

Source: derived here.
-/
@[reassoc]
theorem refinementHomotopy_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    sequentialProductMap α ≫ refinementHomotopy B r s hr hs h =
      refinementHomotopy A r s hr hs h ≫
        sequentialProductMap (Functor.whiskerLeft hr.functor.op α) := by
  rw [refinementHomotopy, refinementHomotopy, Preadditive.comp_neg, Preadditive.neg_comp,
    refinementIntervalMap_naturality]

/-- **The original constant diagonal reads a signed refinement interval length.**
For $X\in C$, the native constant tower $A_X$, monotone $r\le s$ and $n\in\mathbb N$,
$\Delta_X;H_{s,r};\pi_n=-(s(n)-r(n))\,\mathrm{id}_X$.
The reader uses the same original diagonal and r-product coordinate.

Source: derived here.
-/
@[reassoc]
theorem constantDiagonal_refinementHomotopy (X : C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) (n : ℕ) :
    constantDiagonal X ≫ refinementHomotopy ((Functor.const ℕᵒᵖ).obj X) r s hr hs h ≫
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ (Functor.const ℕᵒᵖ).obj X).obj (op n)) n =
        -((s n - r n) • 𝟙 X) := by
  rw [refinementHomotopy_π, Preadditive.comp_neg, constantDiagonal_intervalSum]

end CategoryTheory.Limits.SequentialSubsequence
