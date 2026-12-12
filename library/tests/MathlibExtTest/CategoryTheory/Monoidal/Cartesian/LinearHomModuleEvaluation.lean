/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleArithmetic

/-!
Consumers of the whole-parameter evaluation classifier and its arithmetic. The additive section
uses arbitrary internal rings. Scalar multiplication of evaluations requires commutative scalars.
The classifier section uses only the three indicated closed objects and the defining equalizer.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace LinearHomModuleEvaluationTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Additive

variable {R : C} [RingObj R] {M N : ModuleObjCat R} {A T : C}

example (f g : M.X ⊗ A ⟶ N.X)
    (hf : ModuleObjCat.IsLinearEvaluation M N f)
    (hg : ModuleObjCat.IsLinearEvaluation M N g) :
    ModuleObjCat.IsLinearEvaluation M N (f + -g) :=
  ModuleObjCat.IsLinearEvaluation.add hf (ModuleObjCat.IsLinearEvaluation.neg hg)

example : ModuleObjCat.IsLinearEvaluation M N (0 : M.X ⊗ A ⟶ N.X) :=
  ModuleObjCat.IsLinearEvaluation.zero M N A

example (f g : M.X ⊗ A ⟶ N.X) (x : T ⟶ M.X) (a : T ⟶ A) :
    ModuleObjCat.linearEvaluationValue (f + -g) x a =
      ModuleObjCat.linearEvaluationValue f x a - ModuleObjCat.linearEvaluationValue g x a := by
  rw [ModuleObjCat.linearEvaluationValue_add, ModuleObjCat.linearEvaluationValue_neg,
    sub_eq_add_neg]

end Additive

section Scalar

variable {R : C} [CommRingObj R] {M N : ModuleObjCat R} {A T : C}

example (c : A ⟶ R) (f : M.X ⊗ A ⟶ N.X)
    (hf : ModuleObjCat.IsLinearEvaluation M N f) :
    ModuleObjCat.IsLinearEvaluation M N ((snd M.X A ≫ c) • f) :=
  ModuleObjCat.IsLinearEvaluation.smul c hf

example (c : A ⟶ R) (f : M.X ⊗ A ⟶ N.X) (x : T ⟶ M.X) (a : T ⟶ A) :
    ModuleObjCat.linearEvaluationValue ((snd M.X A ≫ c) • f) x a =
      (a ≫ c) • ModuleObjCat.linearEvaluationValue f x a :=
  ModuleObjCat.linearEvaluationValue_smul c f x a

end Scalar

section Classifier

variable {R : C} [RingObj R] (M N : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]

example {A : C} (ev : M.X ⊗ A ⟶ N.X)
    (h : ModuleObjCat.IsLinearEvaluation M N ev) :
    ModuleObjCat.linearHomEvaluation M N
      (ModuleObjCat.classifyLinearEvaluation M N ev h) = ev :=
  ModuleObjCat.classifyLinearEvaluation_evaluation M N ev h

example {A : C} (f : A ⟶ ModuleObjCat.linearHom M N) :
    ModuleObjCat.classifyLinearEvaluation M N (ModuleObjCat.linearHomEvaluation M N f)
      (ModuleObjCat.linearHomEvaluation_linear M N f) = f :=
  ModuleObjCat.classifyLinearEvaluation_linearHomEvaluation M N f

example {A : C} (ev : M.X ⊗ A ⟶ N.X) (h : ModuleObjCat.IsLinearEvaluation M N ev) :
    h.toFamily.hom = MonoidalClosed.curry ev :=
  ModuleObjCat.IsLinearEvaluation.toFamily_hom h

/-- A linear evaluation and the zero evaluation classify the same arrow only if they agree. -/
example {A : C} (ev : M.X ⊗ A ⟶ N.X) (h : ModuleObjCat.IsLinearEvaluation M N ev)
    (h0 : ModuleObjCat.classifyLinearEvaluation M N ev h =
      ModuleObjCat.classifyLinearEvaluation M N 0 (ModuleObjCat.IsLinearEvaluation.zero M N A)) :
    ev = 0 := by
  have := congrArg (ModuleObjCat.linearHomEvaluation M N) h0
  rwa [ModuleObjCat.classifyLinearEvaluation_evaluation,
    ModuleObjCat.classifyLinearEvaluation_evaluation] at this

example {A T : C} (ev : M.X ⊗ A ⟶ N.X)
    (h : ModuleObjCat.IsLinearEvaluation M N ev) (x : T ⟶ M.X) (a : T ⟶ A) :
    ModuleObjCat.evaluationPoints M N x
      (a ≫ ModuleObjCat.classifyLinearEvaluation M N ev h) =
        ModuleObjCat.linearEvaluationValue ev x a :=
  ModuleObjCat.classifyLinearEvaluation_value M N ev h x a

example {A : C} {f g : A ⟶ ModuleObjCat.linearHom M N}
    (h : ∀ {T : C} (a : T ⟶ A) (x : T ⟶ M.X),
      ModuleObjCat.evaluationPoints M N x (a ≫ f) =
        ModuleObjCat.evaluationPoints M N x (a ≫ g)) : f = g :=
  ModuleObjCat.evaluationPoints_ext M N h

end Classifier

end LinearHomModuleEvaluationTest
