/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.StructuralSetTheory.NaturalNumbersObject
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Parametrized recursion for natural numbers objects

Ordinary natural-number recursion implies parametrized recursion when the parameter object is
exponentiable. The initial value and the successor operation may both depend on the parameter.
The construction recurses into the exponential object, then uncurries. In a cartesian closed
category it therefore works for every parameter object, without assuming a standard external
natural-number carrier.

## References

* [M. Shulman, *Comparing material and structural set theories*
    (§3, structural infinity, p. 12)][shulman2018materialStructural]
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.StructuralSetTheory.NaturalNumbersObject

open Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {A X : C} [Closed A]

/-- The successor operation on the exponential object, keeping the parameter fixed. -/
def paramStep (s : A ⊗ X ⟶ X) : (ihom A).obj X ⟶ (ihom A).obj X :=
  curry (lift (fst A ((ihom A).obj X)) ((ihom.ev A).app X) ≫ s)

/-- Uncurrying the exponential successor gives the original parameter-dependent operation. -/
theorem uncurry_comp_paramStep {Y : C} (f : Y ⟶ (ihom A).obj X) (s : A ⊗ X ⟶ X) :
    uncurry (f ≫ paramStep s) = lift (fst A Y) (uncurry f) ≫ s := by
  rw [uncurry_natural_left, paramStep, uncurry_curry]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  simp [uncurry_eq]

variable [HasTerminal C] (N : NaturalNumbersObject C)

/-- Recursion with a fixed parameter, an initial value depending on it, and a
parameter-dependent successor operation. -/
def paramRecMap (z : A ⟶ X) (s : A ⊗ X ⟶ X) : A ⊗ N.obj ⟶ X :=
  uncurry (N.recMap (curry (fst A (⊤_ C) ≫ z)) (paramStep s))

/-- At zero, recursion on an exponentiable parameter object and a natural numbers object
evaluates to the initial value of the retained parameter. -/
theorem zero_paramRecMap (z : A ⟶ X) (s : A ⊗ X ⟶ X) :
    A ◁ N.zero ≫ N.paramRecMap z s = fst A (⊤_ C) ≫ z := by
  rw [paramRecMap, ← uncurry_natural_left, N.zero_recMap, uncurry_curry]

/-- Advancing the natural-number coordinate applies the successor operation to the retained
parameter and the previous recursion value. The parameter object is exponentiable. -/
theorem succ_paramRecMap (z : A ⟶ X) (s : A ⊗ X ⟶ X) :
    A ◁ N.succ ≫ N.paramRecMap z s = lift (fst A N.obj) (N.paramRecMap z s) ≫ s := by
  rw [paramRecMap, ← uncurry_natural_left, N.succ_recMap, uncurry_comp_paramStep]

/-- A map from an exponentiable parameter object times a natural numbers object equals the
recursion map if it has the prescribed parameter-dependent initial value and intertwines
successor with the parameter-dependent operation. -/
theorem paramRecMap_unique (z : A ⟶ X) (s : A ⊗ X ⟶ X) (f : A ⊗ N.obj ⟶ X)
    (hz : A ◁ N.zero ≫ f = fst A (⊤_ C) ≫ z)
    (hs : A ◁ N.succ ≫ f = lift (fst A N.obj) f ≫ s) : f = N.paramRecMap z s := by
  have h := N.recMap_unique (curry (fst A (⊤_ C) ≫ z)) (paramStep s) (curry f)
    (by rw [← curry_natural_left, hz]) (by
      rw [← curry_natural_left, hs]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_comp_paramStep, uncurry_curry])
  simpa [paramRecMap] using congrArg uncurry h

/-- An ordinary natural numbers object has parametrized recursion for every exponentiable
parameter object. In particular, this holds for all parameters in a cartesian closed category.

Source: [M. Shulman, *Comparing material and structural set theories*
  (§3, structural infinity, p. 12)][shulman2018materialStructural]. -/
theorem parametrized_recursion (z : A ⟶ X) (s : A ⊗ X ⟶ X) :
    ∃! f : A ⊗ N.obj ⟶ X,
      A ◁ N.zero ≫ f = fst A (⊤_ C) ≫ z ∧
      A ◁ N.succ ≫ f = lift (fst A N.obj) f ≫ s := by
  refine ⟨N.paramRecMap z s, ⟨N.zero_paramRecMap z s, N.succ_paramRecMap z s⟩, ?_⟩
  intro f hf
  exact N.paramRecMap_unique z s f hf.1 hf.2

end CategoryTheory.StructuralSetTheory.NaturalNumbersObject
