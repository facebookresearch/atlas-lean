/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive product comparisons for sequential Roos maps

An additive functor preserving countable products sends the original
identity-minus-shift map to the difference of the mapped tower. The
comparison is the native product isomorphism and retains every original
product projection. No comparison isomorphism is supplied as a premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]
  [PreservesLimitsOfShape (Discrete ℕ) F]

/-- The native product comparison for the original objects of a tower. -/
def sequentialProductFunctorIso (A : ℕᵒᵖ ⥤ C) :
    F.obj (sequentialProduct A) ≅ sequentialProduct (A ⋙ F) :=
  PreservesProduct.iso F (fun n : ℕ => A.obj (op n))

/-- The native comparison retains the mapped original nth projection. -/
@[reassoc (attr := simp)]
theorem sequentialProductFunctorIso_hom_π (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialProductFunctorIso F A).hom ≫
        Pi.π (fun n : ℕ => F.obj (A.obj (op n))) n =
      F.map (Pi.π (fun n : ℕ => A.obj (op n)) n) := by
  simp only [sequentialProductFunctorIso, PreservesProduct.iso_hom,
    piComparison_comp_π]

/-- The inverse comparison reads an original mapped projection as the
corresponding mapped-tower product projection. -/
@[reassoc (attr := simp)]
theorem sequentialProductFunctorIso_inv_map_π (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialProductFunctorIso F A).inv ≫
        F.map (Pi.π (fun n : ℕ => A.obj (op n)) n) =
      Pi.π (fun n : ℕ => F.obj (A.obj (op n))) n := by
  rw [← sequentialProductFunctorIso_hom_π F A n,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The original difference commutes with the actual native product
comparison under an additive product-preserving functor. -/
theorem sequentialProductFunctorIso_difference (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialDifference A) ≫ (sequentialProductFunctorIso F A).hom =
      (sequentialProductFunctorIso F A).hom ≫ sequentialDifference (A ⋙ F) := by
  apply Pi.hom_ext
  intro n
  let π (k : ℕ) : sequentialProduct A ⟶ A.obj (op k) :=
    Pi.π (fun j : ℕ => A.obj (op j)) k
  let ρ (k : ℕ) : sequentialProduct (A ⋙ F) ⟶ F.obj (A.obj (op k)) :=
    Pi.π (fun j : ℕ => (A ⋙ F).obj (op j)) k
  let e := (sequentialProductFunctorIso F A).hom
  let δ := sequentialDifference A
  let δF := sequentialDifference (A ⋙ F)
  let t := A.map (homOfLE (Nat.le_succ n)).op
  have hπ : e ≫ ρ n = F.map (π n) := sequentialProductFunctorIso_hom_π F A n
  have hπNext : e ≫ ρ (n + 1) = F.map (π (n + 1)) :=
    sequentialProductFunctorIso_hom_π F A (n + 1)
  have hδ : δ ≫ π n = π n - π (n + 1) ≫ t := sequentialDifference_π A n
  have hδF : δF ≫ ρ n = ρ n - ρ (n + 1) ≫ F.map t := sequentialDifference_π (A ⋙ F) n
  have hLeft : (F.map δ ≫ e) ≫ ρ n = F.map (π n) - F.map (π (n + 1) ≫ t) := by
    calc
      _ = F.map δ ≫ (e ≫ ρ n) := Category.assoc (F.map δ) e (ρ n)
      _ = F.map δ ≫ F.map (π n) := congrArg (fun k => F.map δ ≫ k) hπ
      _ = F.map (δ ≫ π n) := (F.map_comp δ (π n)).symm
      _ = F.map (π n - π (n + 1) ≫ t) :=
        congrArg (fun k : sequentialProduct A ⟶ A.obj (op n) => F.map k) hδ
      _ = _ := F.map_sub
  have hRight : (e ≫ δF) ≫ ρ n = F.map (π n) - F.map (π (n + 1) ≫ t) := by
    calc
      _ = e ≫ (δF ≫ ρ n) := Category.assoc e δF (ρ n)
      _ = e ≫ (ρ n - ρ (n + 1) ≫ F.map t) := congrArg (fun k => e ≫ k) hδF
      _ = (e ≫ ρ n) - (e ≫ (ρ (n + 1) ≫ F.map t)) :=
        Preadditive.comp_sub e (ρ n) (ρ (n + 1) ≫ F.map t)
      _ = (e ≫ ρ n) - ((e ≫ ρ (n + 1)) ≫ F.map t) :=
        congrArg (fun k => (e ≫ ρ n) - k) (Category.assoc e (ρ (n + 1)) (F.map t)).symm
      _ = F.map (π n) - (F.map (π (n + 1)) ≫ F.map t) :=
        congrArg₂ (fun k l : F.obj (sequentialProduct A) ⟶ F.obj (A.obj (op n)) => k - l)
          hπ (congrArg (fun k => k ≫ F.map t) hπNext)
      _ = _ := congrArg (fun k => F.map (π n) - k) (F.map_comp (π (n + 1)) t).symm
  exact hLeft.trans hRight.symm

/-- The native comparison is natural in arbitrary morphisms of the
original towers. -/
@[reassoc]
theorem sequentialProductFunctorIso_naturality
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    F.map (sequentialProductMap α) ≫ (sequentialProductFunctorIso F B).hom =
      (sequentialProductFunctorIso F A).hom ≫
        sequentialProductMap (Functor.whiskerRight α F) := by
  apply Pi.hom_ext
  intro n
  let pA : sequentialProduct A ⟶ A.obj (op n) := Pi.π (fun j : ℕ => A.obj (op j)) n
  let pB : sequentialProduct B ⟶ B.obj (op n) := Pi.π (fun j : ℕ => B.obj (op j)) n
  let qA : sequentialProduct (A ⋙ F) ⟶ F.obj (A.obj (op n)) :=
    Pi.π (fun j : ℕ => (A ⋙ F).obj (op j)) n
  let qB : sequentialProduct (B ⋙ F) ⟶ F.obj (B.obj (op n)) :=
    Pi.π (fun j : ℕ => (B ⋙ F).obj (op j)) n
  let eA := (sequentialProductFunctorIso F A).hom
  let eB := (sequentialProductFunctorIso F B).hom
  let f := α.app (op n)
  let m := sequentialProductMap α
  let mF := sequentialProductMap (Functor.whiskerRight α F)
  have hA : eA ≫ qA = F.map pA := sequentialProductFunctorIso_hom_π F A n
  have hB : eB ≫ qB = F.map pB := sequentialProductFunctorIso_hom_π F B n
  have hm : m ≫ pB = pA ≫ f := sequentialProductMap_π α n
  have hmF : mF ≫ qB = qA ≫ F.map f := sequentialProductMap_π (Functor.whiskerRight α F) n
  have hLeft : (F.map m ≫ eB) ≫ qB = F.map (pA ≫ f) := by
    calc
      _ = F.map m ≫ (eB ≫ qB) := Category.assoc (F.map m) eB qB
      _ = F.map m ≫ F.map pB := congrArg (fun k => F.map m ≫ k) hB
      _ = F.map (m ≫ pB) := (F.map_comp m pB).symm
      _ = _ := congrArg (fun k : sequentialProduct A ⟶ B.obj (op n) => F.map k) hm
  have hRight : (eA ≫ mF) ≫ qB = F.map (pA ≫ f) := by
    calc
      _ = eA ≫ (mF ≫ qB) := Category.assoc eA mF qB
      _ = eA ≫ (qA ≫ F.map f) := congrArg (fun k => eA ≫ k) hmF
      _ = (eA ≫ qA) ≫ F.map f := (Category.assoc eA qA (F.map f)).symm
      _ = F.map pA ≫ F.map f := congrArg (fun k => k ≫ F.map f) hA
      _ = _ := (F.map_comp pA f).symm
  exact hLeft.trans hRight.symm

end CategoryTheory.Limits
