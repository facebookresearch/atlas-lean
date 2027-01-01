/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalResolutionModel
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# A bounded-below total with termwise projectives dualizes to a K-injective complex

For a down-indexed bicomplex in the opposite category with projective entries
and an existing total, each total term is projective.
Its unop therefore has injective terms. A lower bound
on the first index and vanishing of the negative second index give a lower
bound on the total, so the native theorem makes its unop K-injective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- A total term dualizes the diagonal coproduct of projective terms. -/
lemma injective_unop_total_X [∀ p q, Projective ((K.X p).X q)] (n : ℤ) :
    Injective (((K.total (ComplexShape.down ℤ)).unop).X n) := by
  let : Projective ((K.total (ComplexShape.down ℤ)).X n) :=
    HomologicalComplex₂.projective_total_X (ComplexShape.down ℤ) K (fun _ _ => inferInstance) n
  change Injective (Opposite.unop ((K.total (ComplexShape.down ℤ)).X n))
  infer_instance

variable (a : ℤ)
  (hfirst : ∀ p q : ℤ, p < a → IsZero ((K.X p).X q))
  (hsecond : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q))

include hfirst hsecond

/-- Below the original bound every summand of a total degree is zero. -/
lemma isZero_total_X_of_lower_bound (n : ℤ) (hn : n < a) :
    IsZero ((K.total (ComplexShape.down ℤ)).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℤ)
  intro p q hpq
  change p + q = n at hpq
  have hcell : IsZero ((K.X p).X q) := by
    by_cases hp : p < a
    · exact hfirst p q hp
    · exact hsecond p q (by omega)
  exact hcell.eq_of_src _ _

/-- The unop total has the original cochain lower bound. -/
lemma unop_total_isStrictlyGE :
    CochainComplex.IsStrictlyGE (K.total (ComplexShape.down ℤ)).unop a := by
  let T : CochainComplex C ℤ := (K.total (ComplexShape.down ℤ)).unop
  change CochainComplex.IsStrictlyGE T a
  refine (CochainComplex.isStrictlyGE_iff T a).2 ?_
  intro n hn
  change IsZero (Opposite.unop ((K.total (ComplexShape.down ℤ)).X n))
  exact (isZero_total_X_of_lower_bound K a hfirst hsecond n hn).unop

/-- The native bounded injective-complex theorem applies to this same total. -/
lemma unop_total_isKInjective [∀ p q, Projective ((K.X p).X q)] :
    CochainComplex.IsKInjective (K.total (ComplexShape.down ℤ)).unop := by
  let T : CochainComplex C ℤ := (K.total (ComplexShape.down ℤ)).unop
  have hGE : CochainComplex.IsStrictlyGE T a :=
    unop_total_isStrictlyGE K a hfirst hsecond
  have hInj (n : ℤ) : Injective (T.X n) := injective_unop_total_X K n
  exact @CochainComplex.isKInjective_of_injective C _ _ T a hGE hInj

end HomologicalComplex₂
