/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedSingleUpperBound
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Upper amplitude for a bounded-below complex with an upper bound

For an additive functor `F : C ⥤ D` and an explicit ordinary-derived bound
`d : ℕ`, a complex with cohomology in the finite interval `[a,b]` has derived
image with cohomology at most `b+d`. The proof inducts on the finite interval
using the canonical truncation triangle and reconstructs each one-degree layer
as a single object. The input belongs to the bounded-below derived category.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- A complex concentrated cohomologically in degree `b` has derived image
bounded above by `b+d`, under the primitive ordinary-derived coefficient bound. -/
private theorem rightDerivedPlus_one_degree_isLE (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] [K.IsLE b] :
    (F.rightDerivedFunctorPlus.obj K).IsLE (b + (d : ℤ)) := by
  obtain ⟨A, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Plus.ι.obj K) b
  let q : K ≅ (DerivedCategory.Plus.singleFunctor C b).obj A :=
    DerivedCategory.Plus.ι.preimageIso e
  letI := F.rightDerivedPlus_single_degree_isLE_of_ordinary_bound d hF A b
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
    (F.rightDerivedFunctorPlus.mapIso q).symm _

/-- Finite canonical truncation induction transfers the ordinary coefficient
bound to the right-derived image of a complex in `[a,b]`. -/
private theorem rightDerivedPlus_interval_isLE_aux (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (n : ℕ) (a : ℤ) (K : DerivedCategory.Plus C)
    [K.IsGE a] [K.IsLE (a + (n : ℤ))] :
    (F.rightDerivedFunctorPlus.obj K).IsLE (a + (n : ℤ) + (d : ℤ)) := by
  induction n generalizing K with
  | zero =>
    letI hKa : K.IsLE a := by simpa only [Nat.cast_zero, add_zero] using
      (inferInstance : K.IsLE (a + ((0 : ℕ) : ℤ)))
    simpa only [Nat.cast_zero, add_zero] using
      F.rightDerivedPlus_one_degree_isLE d hF K a
  | succ n ih =>
    let b : ℤ := a + ((n + 1 : ℕ) : ℤ)
    let t : TStructure (DerivedCategory.Plus C) := DerivedCategory.Plus.TStructure.t
    let T := (t.triangleLTGE b).obj K
    have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
      t.triangleLTGE_distinguished b K
    letI h₁GE : T.obj₁.IsGE a := by
      change t.IsGE ((t.truncLT b).obj K) a
      infer_instance
    letI h₁LE : T.obj₁.IsLE (a + (n : ℤ)) := by
      change t.IsLE ((t.truncLT b).obj K) (a + (n : ℤ))
      exact t.isLE_truncLT_obj K b _ (by dsimp [b]; omega)
    letI h₃GE : T.obj₃.IsGE b := by
      change t.IsGE ((t.truncGE b).obj K) b
      infer_instance
    letI h₃LE : T.obj₃.IsLE b := by
      change t.IsLE ((t.truncGE b).obj K) b
      infer_instance
    have h₁ := ih T.obj₁
    have h₃ := F.rightDerivedPlus_one_degree_isLE d hF T.obj₃ b
    letI := h₁
    have h₁' : (F.rightDerivedFunctorPlus.obj T.obj₁).IsLE (b + (d : ℤ)) :=
      DerivedCategory.Plus.TStructure.t.isLE_of_le _
        (a + (n : ℤ) + (d : ℤ)) (b + (d : ℤ)) (by dsimp [b]; omega)
    have h := DerivedCategory.Plus.TStructure.t.isLE₂
      (F.rightDerivedFunctorPlus.mapTriangle.obj T)
      (F.rightDerivedFunctorPlus.map_distinguished T hT) (b + (d : ℤ)) h₁' h₃
    simpa only [b, Nat.cast_add, Nat.cast_one] using h

/-- Under an ordinary right-derived bound `d`, the bounded-below
right-derived functor sends every finite cohomological interval `[a,b]`
into the upper range `≤ b+d`. -/
theorem rightDerivedPlus_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    (F.rightDerivedFunctorPlus.obj K).IsLE (b + (d : ℤ)) := by
  by_cases hab : a ≤ b
  · have hlen : a + ((b - a).toNat : ℤ) = b := by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ b - a)]
      omega
    letI hupper : K.IsLE (a + ((b - a).toNat : ℤ)) := by
      simpa only [hlen] using (inferInstance : K.IsLE b)
    simpa only [hlen] using F.rightDerivedPlus_interval_isLE_aux d hF (b-a).toNat a K
  · have hK : IsZero K := DerivedCategory.Plus.TStructure.t.isZero K b a (by omega)
    exact DerivedCategory.Plus.TStructure.t.isLE_of_isZero
      (F.rightDerivedFunctorPlus.map_isZero hK) _

/-- Every bounded-below derived object carries a lower cohomological
bound. Thus the finite-interval theorem needs only an explicit upper input bound. -/
theorem rightDerivedPlus_isLE_of_ordinary_bound_on_plus (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsLE b] :
    (F.rightDerivedFunctorPlus.obj K).IsLE (b + (d : ℤ)) := by
  obtain ⟨a, ha⟩ := K.property
  letI hKa : K.IsGE a := by
    exact (DerivedCategory.Plus.isGE_ι_obj_iff K a).1 ha
  exact F.rightDerivedPlus_isLE_of_ordinary_bound d hF K a b

end CategoryTheory.Functor
