/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra
import Mathlib.Tactic.FinCases

/-!
# Tests for the normalized shuffle product

Let `A` be a simplicial commutative algebra over a commutative ring `k`. In bidegree `(1, 1)`
the two shuffles give opposite signs and interchange the two degeneracies. The scalar check
compares the tensor unit with the algebra map in degree zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels MathlibExt.CategoryTheory.DGModelContracts
open WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted

namespace MathlibExtTest.SimplicialShuffleDGAlgebra

private def lr : Shuffle 1 1 := ⟨{0}, by simp⟩
private def rl : Shuffle 1 1 := ⟨{1}, by simp⟩

private lemma both : (Finset.univ : Finset (Shuffle 1 1)) = {lr, rl} := by
  symm
  apply Finset.eq_univ_iff_forall.mpr
  intro s
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property
  fin_cases i
  · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hi))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext hi))

private lemma degreeOne {k : Type*} [CommRing k] (A : SAlg k) (x y : A.obj (.op (.mk 1))) :
    rawShuffle A 1 1 x y = A.σ 1 x * A.σ 0 y - A.σ 0 x * A.σ 1 y := by
  have h₀ : leftProjection lr = SimplexCategory.σ 1 := by ext i; fin_cases i <;> decide
  have h₁ : rightProjection lr = SimplexCategory.σ 0 := by ext i; fin_cases i <;> decide
  have h₂ : leftProjection rl = SimplexCategory.σ 0 := by ext i; fin_cases i <;> decide
  have h₃ : rightProjection rl = SimplexCategory.σ 1 := by ext i; fin_cases i <;> decide
  have hn : lr ≠ rl := by decide
  rw [rawShuffle, both, Finset.sum_pair hn]
  rw [h₀, h₁, h₂, h₃, show inversions lr = 0 by decide, show inversions rl = 1 by decide]
  simp [SimplicialObject.σ, sub_eq_add_neg]

variable {k : Type*} [CommRing k] (A : SAlg k)

private abbrev model := simplicial_shuffle_dg_algebra k A

example (x y : (model A).1.X.X (-1)) :
    let m := (model A).2
    let a := coefficient A 1 (m.complexIso.hom.f (-1) x)
    let b := coefficient A 1 (m.complexIso.hom.f (-1) y)
    coefficient A 2 (m.complexIso.hom.f (-2) (multiplyHomogeneous (model A).1 x y (by decide))) =
      A.σ 1 a * A.σ 0 b - A.σ 0 a * A.σ 1 b :=
  ((model A).2.product 1 1 x y).trans (degreeOne A _ _)

example (c : k) :
    let m := (model A).2
    let t := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat k))).inv c
    coefficient A 0 (m.complexIso.hom.f 0 ((MonObj.one (X := (model A).1.X)).f 0 t)) =
      algebraMap k _ c := by
  dsimp only
  rw [(model A).2.unit]
  simp [unitScalar]

end MathlibExtTest.SimplicialShuffleDGAlgebra
