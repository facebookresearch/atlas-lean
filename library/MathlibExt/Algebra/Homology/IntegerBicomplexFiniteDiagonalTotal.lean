/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.FiniteSupportCoproduct
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.TotalComplex

/-! A lower horizontal bound and nonnegative vertical support make every integer diagonal finite. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Finite diagonal support constructs the integer total without infinite coproducts. -/
theorem hasTotal_downInt_of_lower_horizontal_bound_and_nonnegative_rows
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (a : ℤ) (hbelow : ∀ p q : ℤ, p < a → IsZero ((K.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q)) :
    K.HasTotal (ComplexShape.down ℤ) := by
  classical
  change K.toGradedObject.HasMap
    (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  intro n
  let J := (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
    (ComplexShape.down ℤ)) ⁻¹' {n}
  let X : J → C := fun i => (K.X i.val.1).X i.val.2
  let S : Set J := {i | a ≤ i.val.1 ∧ 0 ≤ i.val.2}
  change HasCoproduct X
  let f : S → Fin ((n - a).toNat + 1) := fun i => ⟨i.val.val.2.toNat, by
    have hp := i.property.1
    have hq := i.property.2
    have hd := i.val.property
    change i.val.val.1 + i.val.val.2 = n at hd
    omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hnat : i.val.val.2.toNat = j.val.val.2.toNat := congrArg Fin.val hij
    have hiq := i.property.2
    have hjq := j.property.2
    have hi := i.val.property
    have hj := j.val.property
    change i.val.val.1 + i.val.val.2 = n at hi
    change j.val.val.1 + j.val.val.2 = n at hj
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · omega
    · omega
  letI : Finite S := Finite.of_injective f hf
  apply hasCoproduct_of_finiteSupport X S
  intro i hi
  by_cases hp : i.val.1 < a
  · exact hbelow i.val.1 i.val.2 hp
  · have hq : i.val.2 < 0 := by
      change ¬ (a ≤ i.val.1 ∧ 0 ≤ i.val.2) at hi
      omega
    exact hneg i.val.1 i.val.2 hq

end HomologicalComplex₂
