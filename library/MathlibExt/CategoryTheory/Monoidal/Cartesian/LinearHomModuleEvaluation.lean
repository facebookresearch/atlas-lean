/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomRepresentability

/-!
# Whole-parameter evaluation and the internal linear-Hom classifier

In a braided Cartesian category with an internal ring `R`, an arrow `ev : M.X ⊗ A ⟶ N.X` has value
`lift x a ≫ ev` at a generalized vector `x : T ⟶ M.X` and parameter `a : T ⟶ A`. It is linear when
`ev(x + y, a) = ev(x, a) + ev(y, a)` and `ev(r • x, a) = r • ev(x, a)` for every parameter object
`T`. If `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X` are closed and the defining equalizer of `linearHom M N`
exists, linear arrows `M.X ⊗ A ⟶ N.X` correspond to arrows `A ⟶ linearHom M N`, through the native
vector-first evaluation `(M.X ◁ f) ≫ evaluation M N`; equality is detected on generalized points.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

/-- In a Cartesian category, the value of `ev : X ⊗ A ⟶ Y` at a generalized vector `x : T ⟶ X` and
a generalized parameter `a : T ⟶ A` is `lift x a ≫ ev : T ⟶ Y`. -/
def linearEvaluationValue {X Y A T : C} (ev : X ⊗ A ⟶ Y) (x : T ⟶ X) (a : T ⟶ A) :
    T ⟶ Y := lift x a ≫ ev

/-- For internal `R`-modules `M,N` in a braided Cartesian category, `ev : M.X ⊗ A ⟶ N.X` is
linear in its vector argument when, for every object `T`, `x y : T ⟶ M.X`, `r : T ⟶ R` and
`a : T ⟶ A`, its values satisfy `ev(x + y, a) = ev(x, a) + ev(y, a)` and
`ev(r • x, a) = r • ev(x, a)`. -/
structure IsLinearEvaluation {A : C} (M N : ModuleObjCat R) (ev : M.X ⊗ A ⟶ N.X) : Prop where
  /-- The value at a sum of generalized vectors is the sum of the values. -/
  map_add : ∀ {T : C} (x y : T ⟶ M.X) (a : T ⟶ A),
    linearEvaluationValue ev (x + y) a =
      linearEvaluationValue ev x a + linearEvaluationValue ev y a
  /-- The value at `r • x` is `r` times the value at `x`, for every generalized scalar `r`. -/
  map_smul : ∀ {T : C} (r : T ⟶ R) (x : T ⟶ M.X) (a : T ⟶ A),
    linearEvaluationValue ev (r • x) a = r • linearEvaluationValue ev x a

/-- For internal `R`-modules `M,N` in a braided Cartesian category with `M.X`, `M.X ⊗ M.X` and
`R ⊗ M.X` closed, a linear `ev : M.X ⊗ A ⟶ N.X` gives the linear-map family over `A` with curried
ambient family `MonoidalClosed.curry ev`. -/
def IsLinearEvaluation.toFamily {A : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    {ev : M.X ⊗ A ⟶ N.X} (h : IsLinearEvaluation M N ev) : LinearMapFamily A M N :=
  LinearMapFamily.ofEvaluation A M N ev
    (by
      let x := fst (M.X ⊗ M.X) A ≫ fst M.X M.X
      let y := fst (M.X ⊗ M.X) A ≫ snd M.X M.X
      let a := snd (M.X ⊗ M.X) A
      have hp : lift (x + y) a = AddMonObj.add (X := M.X) ▷ A := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, whiskerRight_fst]
          change lift x y ≫ AddMonObj.add = fst (M.X ⊗ M.X) A ≫ AddMonObj.add
          rw [show lift x y = fst (M.X ⊗ M.X) A by exact lift_comp_fst_snd _]
        · simp only [lift_snd, whiskerRight_snd, a]
      have ha := h.map_add x y a
      change lift (x + y) a ≫ ev =
        lift (linearEvaluationValue ev x a) (linearEvaluationValue ev y a) ≫ AddMonObj.add at ha
      rw [hp] at ha
      exact ha)
    (by
      let r := fst (R ⊗ M.X) A ≫ fst R M.X
      let x := fst (R ⊗ M.X) A ≫ snd R M.X
      let a := snd (R ⊗ M.X) A
      have hp : lift (r • x) a = ModObj.smul (M := R) (X := M.X) ▷ A := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, whiskerRight_fst]
          change lift r x ≫ ModObj.smul (M := R) (X := M.X) =
            fst (R ⊗ M.X) A ≫ ModObj.smul (M := R) (X := M.X)
          rw [show lift r x = fst (R ⊗ M.X) A by exact lift_comp_fst_snd _]
        · simp only [lift_snd, whiskerRight_snd, a]
          rfl
      have hs := h.map_smul r x a
      change lift (r • x) a ≫ ev = r • linearEvaluationValue ev x a at hs
      rw [hp] at hs
      exact hs)

/-- For internal `R`-modules `M,N` in a braided Cartesian category with `M.X`, `M.X ⊗ M.X` and
`R ⊗ M.X` closed, the family attached to a linear `ev : M.X ⊗ A ⟶ N.X` has curried ambient family
`MonoidalClosed.curry ev`. -/
@[simp]
lemma IsLinearEvaluation.toFamily_hom {A : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    {ev : M.X ⊗ A ⟶ N.X} (h : IsLinearEvaluation M N ev) :
    h.toFamily.hom = MonoidalClosed.curry ev := rfl

section FixedHom

variable (M N : ModuleObjCat R) [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the vector-first evaluation of
`f : A ⟶ linearHom M N` is `(M.X ◁ f) ≫ evaluation M N`. -/
def linearHomEvaluation {A : C} (f : A ⟶ linearHom M N) : M.X ⊗ A ⟶ N.X :=
  (M.X ◁ f) ≫ evaluation M N

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the value of the evaluation of
`f : A ⟶ linearHom M N` at `x : T ⟶ M.X`, `a : T ⟶ A` is `evaluationPoints M N x (a ≫ f)`. -/
lemma linearEvaluationValue_linearHomEvaluation {A T : C} (f : A ⟶ linearHom M N)
    (x : T ⟶ M.X) (a : T ⟶ A) :
    linearEvaluationValue (linearHomEvaluation M N f) x a = evaluationPoints M N x (a ≫ f) := by
  simp only [linearEvaluationValue, linearHomEvaluation, evaluationPoints,
    ← Category.assoc, lift_whiskerLeft]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, arrows `f g : A ⟶ linearHom M N` with
equal vector-first evaluations `linearHomEvaluation M N f = linearHomEvaluation M N g` are equal. -/
lemma linearHomEvaluation_ext {A : C} {f g : A ⟶ linearHom M N}
    (h : linearHomEvaluation M N f = linearHomEvaluation M N g) : f = g := by
  apply (homLinearMapFamilyEquiv A M N).injective
  apply LinearMapFamily.ext
  apply MonoidalClosed.uncurry_injective
  simpa only [homLinearMapFamilyEquiv_uncurry, linearHomEvaluation] using h

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, `f g : A ⟶ linearHom M N` are equal when
`evaluationPoints M N x (a ≫ f) = evaluationPoints M N x (a ≫ g)` for every object `T`, `a : T ⟶ A`
and `x : T ⟶ M.X`. -/
lemma evaluationPoints_ext {A : C} {f g : A ⟶ linearHom M N}
    (h : ∀ {T : C} (a : T ⟶ A) (x : T ⟶ M.X),
      evaluationPoints M N x (a ≫ f) = evaluationPoints M N x (a ≫ g)) : f = g := by
  apply linearHomEvaluation_ext M N
  have he := h (snd M.X A) (fst M.X A)
  simpa only [evaluationPoints, ← lift_whiskerLeft_assoc, lift_fst_snd, Category.id_comp,
    linearHomEvaluation] using he

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the vector-first evaluation of every
`f : A ⟶ linearHom M N` is linear in its vector argument. -/
lemma linearHomEvaluation_linear {A : C} (f : A ⟶ linearHom M N) :
    IsLinearEvaluation M N (linearHomEvaluation M N f) where
  map_add x y a := by
    simp only [linearEvaluationValue_linearHomEvaluation]
    exact evaluationPoints_add M N x y (a ≫ f)
  map_smul r x a := by
    simp only [linearEvaluationValue_linearHomEvaluation]
    exact evaluationPoints_smul M N r x (a ≫ f)

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, a linear `ev : M.X ⊗ A ⟶ N.X` is
classified by `(homLinearMapFamilyEquiv A M N).symm h.toFamily : A ⟶ linearHom M N`. -/
def classifyLinearEvaluation {A : C} (ev : M.X ⊗ A ⟶ N.X) (h : IsLinearEvaluation M N ev) :
    A ⟶ linearHom M N := (homLinearMapFamilyEquiv A M N).symm h.toFamily

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the vector-first evaluation of the
classifier of a linear `ev : M.X ⊗ A ⟶ N.X` is `ev`. -/
@[simp]
lemma classifyLinearEvaluation_evaluation {A : C} (ev : M.X ⊗ A ⟶ N.X)
    (h : IsLinearEvaluation M N ev) :
    linearHomEvaluation M N (classifyLinearEvaluation M N ev h) = ev := by
  rw [linearHomEvaluation, classifyLinearEvaluation, homLinearMapFamilyEquiv_symm_evaluation]
  exact MonoidalClosed.uncurry_curry ev

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, every `f : A ⟶ linearHom M N` is the
classifier of its own vector-first evaluation. -/
@[simp]
lemma classifyLinearEvaluation_linearHomEvaluation {A : C} (f : A ⟶ linearHom M N) :
    classifyLinearEvaluation M N (linearHomEvaluation M N f) (linearHomEvaluation_linear M N f) =
      f :=
  linearHomEvaluation_ext M N (classifyLinearEvaluation_evaluation M N _ _)

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, for a linear `ev`, `x : T ⟶ M.X` and
`a : T ⟶ A`, `evaluationPoints M N x (a ≫ classifyLinearEvaluation M N ev h) = lift x a ≫ ev`. -/
lemma classifyLinearEvaluation_value {A T : C} (ev : M.X ⊗ A ⟶ N.X)
    (h : IsLinearEvaluation M N ev) (x : T ⟶ M.X) (a : T ⟶ A) :
    evaluationPoints M N x (a ≫ classifyLinearEvaluation M N ev h) =
      linearEvaluationValue ev x a := by
  rw [← linearEvaluationValue_linearHomEvaluation, classifyLinearEvaluation_evaluation]

end FixedHom

end CategoryTheory.ModuleObjCat
