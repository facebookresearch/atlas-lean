/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Tactic

/-! Compatible maps from finite prefixes descend through the actual full coproduct. -/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C]

structure PartialCoproductPresentation (X : ℕ → C) where
  «prefix» : ℕ → C
  total : C
  ιPrefix : ∀ N : ℕ, ∀ m : {m : ℕ // m ≤ N}, X m.val ⟶ «prefix» N
  ιTotal : ∀ m : ℕ, X m ⟶ total
  isColimitPrefix : ∀ N : ℕ, IsColimit (Cofan.mk («prefix» N) (ιPrefix N))
  isColimitTotal : IsColimit (Cofan.mk total ιTotal)
  step : ∀ N : ℕ, «prefix» N ⟶ «prefix» (N + 1)
  step_ι : ∀ (N : ℕ) (m : {m : ℕ // m ≤ N}),
    ιPrefix N m ≫ step N = ιPrefix (N + 1) ⟨m.val, Nat.le.step m.property⟩
  toTotal : ∀ N : ℕ, «prefix» N ⟶ total
  toTotal_ι : ∀ (N : ℕ) (m : {m : ℕ // m ≤ N}),
    ιPrefix N m ≫ toTotal N = ιTotal m.val

namespace PartialCoproductPresentation

variable {X : ℕ → C} (P : PartialCoproductPresentation X)

@[reassoc] lemma step_toTotal (N : ℕ) :
    P.step N ≫ P.toTotal (N + 1) = P.toTotal N := by
  apply (P.isColimitPrefix N).hom_ext
  intro m
  change P.ιPrefix N m.as ≫ (P.step N ≫ P.toTotal (N + 1)) =
    P.ιPrefix N m.as ≫ P.toTotal N
  rw [← Category.assoc, P.step_ι, P.toTotal_ι, P.toTotal_ι]

variable {E : C} (u : ∀ N : ℕ, P.prefix N ⟶ E)

noncomputable def compatibleDesc : P.total ⟶ E :=
  P.isColimitTotal.desc (Cofan.mk E
    (fun m => P.ιPrefix m ⟨m, Nat.le_refl m⟩ ≫ u m))

@[reassoc] lemma ιTotal_compatibleDesc (m : ℕ) :
    P.ιTotal m ≫ P.compatibleDesc u =
      P.ιPrefix m ⟨m, Nat.le_refl m⟩ ≫ u m := by
  exact P.isColimitTotal.fac (Cofan.mk E
    (fun m => P.ιPrefix m ⟨m, Nat.le_refl m⟩ ≫ u m)) ⟨m⟩

lemma compatibleLeg
    (hu : ∀ N : ℕ, P.step N ≫ u (N + 1) = u N)
    (N m : ℕ) (hm : m ≤ N) :
    P.ιPrefix N ⟨m, hm⟩ ≫ u N =
      P.ιPrefix m ⟨m, Nat.le_refl m⟩ ≫ u m := by
  induction N generalizing m with
  | zero =>
      have hm0 : m = 0 := by omega
      subst m
      rfl
  | succ N ih =>
      by_cases hmN : m ≤ N
      · rw [← P.step_ι N ⟨m, hmN⟩, Category.assoc, hu N]
        exact ih m hmN
      · have hmeq : m = N + 1 := by omega
        subst m
        rfl

@[reassoc] lemma toTotal_compatibleDesc
    (hu : ∀ N : ℕ, P.step N ≫ u (N + 1) = u N) (N : ℕ) :
    P.toTotal N ≫ P.compatibleDesc u = u N := by
  apply (P.isColimitPrefix N).hom_ext
  intro m
  change P.ιPrefix N m.as ≫ (P.toTotal N ≫ P.compatibleDesc u) =
    P.ιPrefix N m.as ≫ u N
  rw [← Category.assoc, P.toTotal_ι, P.ιTotal_compatibleDesc]
  exact (P.compatibleLeg u hu N m.as.val m.as.property).symm

lemma compatibleDesc_unique
    (hu : ∀ N : ℕ, P.step N ≫ u (N + 1) = u N)
    (f : P.total ⟶ E) (hf : ∀ N : ℕ, P.toTotal N ≫ f = u N) :
    f = P.compatibleDesc u := by
  apply P.isColimitTotal.hom_ext
  intro m
  change P.ιTotal m.as ≫ f = P.ιTotal m.as ≫ P.compatibleDesc u
  calc
    P.ιTotal m.as ≫ f =
        P.ιPrefix m.as ⟨m.as, Nat.le_refl m.as⟩ ≫ u m.as := by
      rw [← P.toTotal_ι m.as ⟨m.as, Nat.le_refl m.as⟩, Category.assoc, hf m.as]
    _ = P.ιTotal m.as ≫ P.compatibleDesc u :=
      (P.ιTotal_compatibleDesc u m.as).symm

end PartialCoproductPresentation
end CategoryTheory.Limits
