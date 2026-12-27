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

public import MathlibExt.Algebra.Homology.MixedComplex.Basic

/-!
# Evaluation of mixed complexes

The mixed operator is a natural transformation from evaluation in one
degree to evaluation in the next. Its naturality square is the defining
compatibility of a mixed-complex morphism with the mixed operator.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Evaluation of the underlying chain complex in degree n. -/
def evaluation (C : Type u) [Category.{v} C] [Preadditive C] (n : ℕ) :
    MixedComplex C ⥤ C :=
  underlyingFunctor C ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) n

/-- The object of the underlying chain complex in the evaluated degree. -/
@[simp]
theorem evaluation_obj (n : ℕ) (M : MixedComplex C) :
    (evaluation C n).obj M = M.underlying.X n :=
  rfl

/-- Evaluation reads the corresponding component of the underlying chain map. -/
@[simp]
theorem evaluation_map (n : ℕ) {M N : MixedComplex C} (f : M ⟶ N) :
    (evaluation C n).map f = f.underlying.f n :=
  rfl

/-- Evaluation in degree `n` is additive. -/
instance (n : ℕ) : (evaluation C n).Additive := by
  unfold evaluation
  infer_instance

/-- The mixed operators as a natural transformation on degree evaluations. -/
def operatorTransformation (n : ℕ) : evaluation C n ⟶ evaluation C (n + 1) where
  app M := M.B n
  naturality {K L} (f : K ⟶ L) := by
    change f.underlying.f n ≫ L.B n = K.B n ≫ f.underlying.f (n + 1)
    exact MixedComplex.Hom.comm_B f n

/-- The component of the operator transformation is the given mixed operator. -/
@[simp]
theorem operatorTransformation_app (n : ℕ) (M : MixedComplex C) :
    (operatorTransformation n).app M = M.B n :=
  rfl

end MixedComplex
