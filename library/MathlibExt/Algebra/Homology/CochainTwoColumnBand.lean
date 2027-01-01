/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic

/-!
# The two-column cochain differential

A cochain map `f : K ⟶ L` determines the two-column differential on
`Kⁿ ⊞ Lⁿ⁻¹`. Its diagonal entries are the original differentials and its
off-diagonal entry is `(-1)ⁿ fⁿ`. The square-zero calculation uses the
original cochain-map square, independently of bounds on either complex.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)

/-- A two-column differential step, with an explicit lower left-column index. -/
def twoColumnStep (n m : ℤ) : K.X n ⊞ L.X m ⟶ K.X (n + 1) ⊞ L.X n :=
  biprod.lift (biprod.fst ≫ K.d n (n + 1))
    (biprod.fst ≫ ((n.negOnePow : ℤ) • f.f n) + biprod.snd ≫ L.d m n)

/-- The first projection retains the original left differential. -/
@[reassoc (attr := simp)]
theorem twoColumnStep_fst (n m : ℤ) :
    twoColumnStep f n m ≫ biprod.fst = biprod.fst ≫ K.d n (n + 1) := by
  simp [twoColumnStep]

/-- The second projection retains the signed original cochain-map component. -/
@[reassoc (attr := simp)]
theorem twoColumnStep_snd (n m : ℤ) :
    twoColumnStep f n m ≫ biprod.snd =
      biprod.fst ≫ ((n.negOnePow : ℤ) • f.f n) + biprod.snd ≫ L.d m n := by
  simp [twoColumnStep]

/-- The sign changes at the next integer degree. -/
theorem twoColumnStep_sign_succ (n : ℤ) :
    ((n + 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
  simp [Int.negOnePow_succ]

/-- Consecutive two-column steps square to zero by the original cochain-map square. -/
theorem twoColumnStep_sq (n m : ℤ) :
    twoColumnStep f n m ≫ twoColumnStep f (n + 1) n = 0 := by
  have hf := f.comm n (n + 1)
  have hs := twoColumnStep_sign_succ n
  apply biprod.hom_ext
  · apply biprod.hom_ext'
    · simp [twoColumnStep, Category.assoc]
    · simp [twoColumnStep, Category.assoc]
  · apply biprod.hom_ext'
    · simp [twoColumnStep, Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        Preadditive.comp_zsmul, Preadditive.zsmul_comp, hs, hf]
    · simp [twoColumnStep, Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

/-- The actual two-column cochain complex, with its original diagonal and signed map entries. -/
def twoColumnBand : CochainComplex C ℤ :=
  CochainComplex.of (fun n : ℤ => K.X n ⊞ L.X (n - 1))
    (fun n => by simpa only [add_sub_cancel_right] using twoColumnStep f n (n - 1))
    (fun n => by
      let transportedStep (i m j : ℤ) (h : j = i) :
          K.X i ⊞ L.X m ⟶ K.X (i + 1) ⊞ L.X j :=
        (congrArg (fun k : ℤ => K.X i ⊞ L.X m ⟶ K.X (i + 1) ⊞ L.X k) h).mpr
          (twoColumnStep f i m)
      have transportedSquare (j k : ℤ) (hj : j = n) (hk : k = n + 1) :
          transportedStep n (n - 1) j hj ≫ transportedStep (n + 1) j k hk = 0 := by
        subst j
        subst k
        exact twoColumnStep_sq f n (n - 1)
      change transportedStep n (n - 1) (n + 1 - 1) (add_sub_cancel_right n 1) ≫
        transportedStep (n + 1) (n + 1 - 1) (n + 1 + 1 - 1)
          (add_sub_cancel_right (n + 1) 1) = 0
      exact transportedSquare (n + 1 - 1) (n + 1 + 1 - 1)
        (add_sub_cancel_right n 1) (add_sub_cancel_right (n + 1) 1))

end CochainComplex
