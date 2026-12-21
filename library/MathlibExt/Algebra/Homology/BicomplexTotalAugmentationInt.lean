/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public meta import Lean.Elab.Tactic.Omega

/-!
# Total augmentation of an integer-indexed bicomplex

An augmentation of the resolution-degree-zero row, annihilating the vertical
map from degree one, gives a chain map from the native total complex. The
construction uses the original total coproduct and its signed differential.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  (A : ChainComplex C ℤ) (α : K.flip.X 0 ⟶ A)
  [K.HasTotal (ComplexShape.down ℤ)]

/-- Resolution-degree-zero terms use the augmentation; all other terms map to zero. -/
def totalAugmentationComponentDownInt (n : ℤ) :
    (K.total (ComplexShape.down ℤ)).X n ⟶ A.X n := by
  classical
  exact K.totalDesc (c₁₂ := ComplexShape.down ℤ)
    (fun p q h => if hq : q = 0 then
      eqToHom (congrArg (fun t : ℤ => (K.X p).X t) hq) ≫ α.f p ≫
        eqToHom (congrArg A.X (by change p + q = n at h; omega))
      else 0)

/-- The total component restricts to the original augmentation in resolution degree zero. -/
@[reassoc]
theorem ι_totalAugmentationComponentDownInt_zero (p : ℤ) :
    K.ιTotal (ComplexShape.down ℤ) p 0 p (by change p + 0 = p; omega) ≫
        K.totalAugmentationComponentDownInt A α p = α.f p := by
  simp only [totalAugmentationComponentDownInt, HomologicalComplex₂.ι_totalDesc]
  simp
  exact Category.comp_id _

/-- Every nonzero resolution-degree summand is killed by the total component. -/
@[reassoc]
theorem ι_totalAugmentationComponentDownInt_ne_zero
    (p q n : ℤ) (h : p + q = n) (hq : q ≠ 0) :
    K.ιTotal (ComplexShape.down ℤ) p q n h ≫
        K.totalAugmentationComponentDownInt A α n = 0 := by
  simp only [totalAugmentationComponentDownInt, HomologicalComplex₂.ι_totalDesc,
    dite_eq_right hq]

private theorem ιOrZero_totalAugmentationComponentDownInt_ne_zero
    (p q n : ℤ) (hq : q ≠ 0) :
    K.ιTotalOrZero (ComplexShape.down ℤ) p q n ≫
        K.totalAugmentationComponentDownInt A α n = 0 := by
  by_cases h : p + q = n
  · rw [K.ιTotalOrZero_eq (ComplexShape.down ℤ) p q n h,
      K.ι_totalAugmentationComponentDownInt_ne_zero A α p q n h hq]
  · rw [K.ιTotalOrZero_eq_zero (ComplexShape.down ℤ) p q n h, Limits.zero_comp]

private theorem d₁_totalAugmentationComponentDownInt_ne_zero
    (p q n : ℤ) (hq : q ≠ 0) :
    K.d₁ (ComplexShape.down ℤ) p q n ≫
        K.totalAugmentationComponentDownInt A α n = 0 := by
  rw [K.d₁_eq' (ComplexShape.down ℤ)
      (show (ComplexShape.down ℤ).Rel p (p - 1) from by
        change p - 1 + 1 = p; omega) q n,
    Linear.units_smul_comp, Category.assoc,
    ιOrZero_totalAugmentationComponentDownInt_ne_zero K A α (p - 1) q n hq,
    Limits.comp_zero, smul_zero]

private theorem d₂_totalAugmentationComponentDownInt_ne_one
    (p q n : ℤ) (hq : q ≠ 1) :
    K.d₂ (ComplexShape.down ℤ) p q n ≫
        K.totalAugmentationComponentDownInt A α n = 0 := by
  rw [K.d₂_eq' (ComplexShape.down ℤ) p
      (show (ComplexShape.down ℤ).Rel q (q - 1) from by
        change q - 1 + 1 = q; omega) n,
    Linear.units_smul_comp, Category.assoc,
    ιOrZero_totalAugmentationComponentDownInt_ne_zero K A α p (q - 1) n (by omega),
    Limits.comp_zero, smul_zero]

/-- The total component is a chain map: the horizontal contribution is the row chain-map
equation, and the only surviving vertical contribution is annihilated by the augmentation. -/
theorem totalAugmentationComponentDownInt_comm
    (hα : ∀ p : ℤ, (K.X p).d 1 0 ≫ α.f p = 0) (n : ℤ) :
    K.totalAugmentationComponentDownInt A α (n + 1) ≫ A.d (n + 1) n =
      (K.total (ComplexShape.down ℤ)).d (n + 1) n ≫
        K.totalAugmentationComponentDownInt A α n := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  rw [HomologicalComplex₂.total_d]
  rw [← Category.assoc, ← Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
    K.ι_D₁ (ComplexShape.down ℤ) (n + 1) n p q h,
    K.ι_D₂ (ComplexShape.down ℤ) (n + 1) n p q h]
  by_cases hq : q = 0
  · subst q
    have hp : p = n + 1 := by change p + 0 = n + 1 at h; omega
    subst p
    rw [K.ι_totalAugmentationComponentDownInt_zero A α (n + 1),
      d₂_totalAugmentationComponentDownInt_ne_one K A α (n + 1) 0 n (by omega), add_zero,
      K.d₁_eq (ComplexShape.down ℤ)
        (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl) 0 n
        (by change n + 0 = n; omega)]
    change α.f (n + 1) ≫ A.d (n + 1) n =
      ((1 : ℤˣ) • ((K.d (n + 1) n).f 0 ≫
        K.ιTotal (ComplexShape.down ℤ) n 0 n (by change n + 0 = n; omega))) ≫
          K.totalAugmentationComponentDownInt A α n
    rw [one_smul, Category.assoc, K.ι_totalAugmentationComponentDownInt_zero A α n]
    exact α.comm (n + 1) n
  · rw [K.ι_totalAugmentationComponentDownInt_ne_zero A α p q (n + 1) h hq,
      Limits.zero_comp, d₁_totalAugmentationComponentDownInt_ne_zero K A α p q n hq,
      zero_add]
    by_cases hq' : q = 1
    · subst q
      have hp : p = n := by change p + 1 = n + 1 at h; omega
      subst p
      rw [K.d₂_eq (ComplexShape.down ℤ) n
          (show (ComplexShape.down ℤ).Rel 1 0 from rfl) n
          (by change n + 0 = n; omega),
        Linear.units_smul_comp, Category.assoc,
        K.ι_totalAugmentationComponentDownInt_zero A α n, hα n, smul_zero]
    · exact (d₂_totalAugmentationComponentDownInt_ne_one K A α p q n hq').symm

/-- The chain map assembled from the row augmentation and its vertical compatibility. -/
def totalAugmentationDownInt
    (hα : ∀ p : ℤ, (K.X p).d 1 0 ≫ α.f p = 0) :
    K.total (ComplexShape.down ℤ) ⟶ A where
  f := K.totalAugmentationComponentDownInt A α
  comm' i j h := by
    have hij : j + 1 = i := by simpa only [ComplexShape.down_Rel] using h
    subst i
    exact K.totalAugmentationComponentDownInt_comm A α hα j

variable {K A}

/-- An actual square of row augmentations induces the corresponding square of total chain maps. -/
theorem totalAugmentationDownInt_naturality
    {L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    {B : ChainComplex C ℤ} [L.HasTotal (ComplexShape.down ℤ)]
    (β : L.flip.X 0 ⟶ B)
    (hα : ∀ p : ℤ, (K.X p).d 1 0 ≫ α.f p = 0)
    (hβ : ∀ p : ℤ, (L.X p).d 1 0 ≫ β.f p = 0)
    (f : K ⟶ L) (g : A ⟶ B)
    (h : ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ)
      (ComplexShape.down ℤ)).map f).f 0 ≫ β = α ≫ g) :
    HomologicalComplex₂.total.map f (ComplexShape.down ℤ) ≫
        L.totalAugmentationDownInt B β hβ =
      K.totalAugmentationDownInt A α hα ≫ g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.comp_f, totalAugmentationDownInt]
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map]
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by change p + 0 = n at hpq; omega
    subst p
    rw [Category.assoc, L.ι_totalAugmentationComponentDownInt_zero B β n,
      ← Category.assoc, K.ι_totalAugmentationComponentDownInt_zero A α n]
    have hc := congrArg (fun k : K.flip.X 0 ⟶ B => k.f n) h
    change (f.f n).f 0 ≫ β.f n = α.f n ≫ g.f n at hc
    exact hc
  · rw [Category.assoc, L.ι_totalAugmentationComponentDownInt_ne_zero B β p q n hpq hq,
      Limits.comp_zero, ← Category.assoc,
      K.ι_totalAugmentationComponentDownInt_ne_zero A α p q n hpq hq,
      Limits.zero_comp]

end HomologicalComplex₂
