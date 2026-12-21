/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentation
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic

/-!
# A genuine integral two-by-two bicomplex and its reduction map

Both columns are Z --id→ Z in degrees one and zero. The horizontal differential is twice the
identity column map. All other objects are zero. Reduction mod two gives a real chain map
annihilating that horizontal map, hence a map out of its categorical cokernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MathlibExtTest.Algebra.Homology.SignedTotalizationFixture

/-- Two adjacent objects with zero objects elsewhere. -/
abbrev pairObjects {D : Type*} [Category D] [HasZeroObject D] (M : D) : ℕ → D
  | 0 => M
  | 1 => M
  | _ + 2 => 0

def downDiff {D : Type*} [Category D] [HasZeroObject D] [HasZeroMorphisms D]
    {M : D} (f : M ⟶ M) : (n : ℕ) → pairObjects M (n + 1) ⟶ pairObjects M n
  | 0 => f
  | _ + 1 => 0

def upDiff {D : Type*} [Category D] [HasZeroObject D] [HasZeroMorphisms D]
    {M : D} (f : M ⟶ M) : (n : ℕ) → pairObjects M n ⟶ pairObjects M (n + 1)
  | 0 => f
  | _ + 1 => 0

abbrev downPair {D : Type*} [Category D] [HasZeroObject D] [HasZeroMorphisms D]
    {M : D} (f : M ⟶ M) : ChainComplex D ℕ :=
  ChainComplex.of (pairObjects M) (downDiff f) (by
    intro n
    cases n <;> exact CategoryTheory.Limits.zero_comp)

abbrev upPair {D : Type*} [Category D] [HasZeroObject D] [HasZeroMorphisms D]
    {M : D} (f : M ⟶ M) : CochainComplex D ℕ :=
  CochainComplex.of (pairObjects M) (upDiff f) (by
    intro n
    cases n <;> exact CategoryTheory.Limits.comp_zero)

abbrev C := ModuleCat ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev Q : C := ModuleCat.of ℤ (ZMod 2)
abbrev column := downPair (𝟙 Z)
abbrev quotientColumn := downPair (𝟙 Q)
abbrev cochainColumn := upPair (𝟙 Z)

/-- The actual square has horizontal times two and vertical identity. -/
abbrev B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  downPair ((2 : ℤ) • 𝟙 column)

abbrev Bup : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  upPair ((2 : ℤ) • 𝟙 cochainColumn)

/-- Integer reduction, as an actual linear morphism. -/
def reduce : Z ⟶ Q :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 2) (1 : ZMod 2))

def reductionComponents : (n : ℕ) → column.X n ⟶ quotientColumn.X n
  | 0 => reduce
  | 1 => reduce
  | _ + 2 => 0

/-- Reduction respects the two nonzero vertical identity maps. -/
def reduceColumn : column ⟶ quotientColumn :=
  ChainComplex.ofHom reductionComponents (by
    intro n
    cases n with
    | zero =>
        change reduce ≫ 𝟙 Q = 𝟙 Z ≫ reduce
        exact (CategoryTheory.Category.comp_id reduce).trans
          (CategoryTheory.Category.id_comp reduce).symm
    | succ n =>
        simp only [column, quotientColumn, ChainComplex.of_d, downDiff,
          reductionComponents, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero])

lemma reduceColumn_kills_two : B.d 1 0 ≫ reduceColumn = 0 := by
  change ((2 : ℤ) • 𝟙 column) ≫ reduceColumn = 0
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      change ((2 : ℤ) • 𝟙 Z) ≫ reduce = 0
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change reduce.hom ((2 : ℤ) • x) = 0
      rw [map_smul]
      have h2 : ∀ y : ZMod 2, (2 : ℤ) • y = 0 := by decide
      exact h2 (reduce.hom x)
  | succ n =>
      cases n with
      | zero =>
          change ((2 : ℤ) • 𝟙 Z) ≫ reduce = 0
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          change reduce.hom ((2 : ℤ) • x) = 0
          rw [map_smul]
          have h2 : ∀ y : ZMod 2, (2 : ℤ) • y = 0 := by decide
          exact h2 (reduce.hom x)
      | succ n =>
          change _ ≫ (0 : column.X (n + 2) ⟶ quotientColumn.X (n + 2)) = 0
          exact CategoryTheory.Limits.comp_zero

/-- The reduction map is earned from the cokernel universal property. -/
def quotientReduction : HomologicalComplex₂.firstColumnCokernel B ⟶ quotientColumn :=
  cokernel.desc (B.d 1 0) reduceColumn reduceColumn_kills_two

/-- The actual total projection followed by reduction of its cokernel. -/
def totalReduction : B.total (ComplexShape.down ℕ) ⟶ quotientColumn :=
  HomologicalComplex₂.firstColumnCokernelProjection B ≫ quotientReduction

lemma totalReduction_column_zero (n : ℕ) :
    B.ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n) ≫
      totalReduction.f n = reduceColumn.f n := by
  simp only [totalReduction, HomologicalComplex.comp_f,
    HomologicalComplex₂.firstColumnCokernelProjection_f]
  rw [← Category.assoc, HomologicalComplex₂.ι_firstColumnCokernelProjectionX_zero]
  have h := congrArg (fun f : column ⟶ quotientColumn => f.f n)
    (cokernel.π_desc (B.d 1 0) reduceColumn reduceColumn_kills_two)
  exact h

lemma totalReduction_column_one :
    B.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫ totalReduction.f 1 = 0 := by
  simp only [totalReduction, HomologicalComplex.comp_f,
    HomologicalComplex₂.firstColumnCokernelProjection_f]
  rw [← Category.assoc,
    HomologicalComplex₂.ι_firstColumnCokernelProjectionX_succ B 0 0 1 rfl,
    CategoryTheory.Limits.zero_comp]

end MathlibExtTest.Algebra.Homology.SignedTotalizationFixture
