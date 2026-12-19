/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleComposition
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Prod

/-!
Consumers for internal composition of complete linear families. The additive section uses an
arbitrary internal ring and the scalar section commutative scalars, both in a Cartesian closed
category with equalizers. The last section assumes only the closed source objects and the three
equalizers that the unit laws involve.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace LinearHomModuleCompositionTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Ring

variable [MonoidalClosed C] [HasEqualizers C] {R : C} [RingObj R] {M N P Q : ModuleObjCat R}

example {A T : C} (f : A ⟶ ModuleObjCat.linearHom M N) (g : A ⟶ ModuleObjCat.linearHom N P)
    (x : T ⟶ M.X) (a : T ⟶ A) :
    ModuleObjCat.linearEvaluationValue (ModuleObjCat.composeLinearEvaluation f g) x a =
      ModuleObjCat.evaluationPoints N P (ModuleObjCat.evaluationPoints M N x (a ≫ f)) (a ≫ g) :=
  ModuleObjCat.composeLinearEvaluation_value f g x a

example {A : C} (f : A ⟶ ModuleObjCat.linearHom M N) (g : A ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.IsLinearEvaluation M P (ModuleObjCat.composeLinearEvaluation f g) :=
  ModuleObjCat.composeLinearEvaluation_linear f g

example {T : C} (q : T ⟶ ModuleObjCat.linearHom M N ⊗ ModuleObjCat.linearHom N P)
    (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x (q ≫ ModuleObjCat.linearHomComposition M N P) =
      ModuleObjCat.evaluationPoints N P
        (ModuleObjCat.evaluationPoints M N x (q ≫ fst _ _)) (q ≫ snd _ _) :=
  ModuleObjCat.linearHomComposition_value M N P q x

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (g : T ⟶ ModuleObjCat.linearHom N P)
    (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x (ModuleObjCat.composeLinearFamily f g) =
      ModuleObjCat.evaluationPoints N P (ModuleObjCat.evaluationPoints M N x f) g :=
  ModuleObjCat.composeLinearFamily_value f g x

example {A T : C} (q : T ⟶ A) (f : A ⟶ ModuleObjCat.linearHom M N)
    (g : A ⟶ ModuleObjCat.linearHom N P) :
    q ≫ ModuleObjCat.composeLinearFamily f g = ModuleObjCat.composeLinearFamily (q ≫ f) (q ≫ g) :=
  ModuleObjCat.composeLinearFamily_reindex q f g

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (g : T ⟶ ModuleObjCat.linearHom N P)
    (h : T ⟶ ModuleObjCat.linearHom P Q) :
    ModuleObjCat.composeLinearFamily (ModuleObjCat.composeLinearFamily f g) h =
      ModuleObjCat.composeLinearFamily f (ModuleObjCat.composeLinearFamily g h) :=
  ModuleObjCat.composeLinearFamily_assoc f g h

example {T : C} (q : T ⟶ 𝟙_ C) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M M x (q ≫ ModuleObjCat.linearHomIdentity M) = x :=
  ModuleObjCat.linearHomIdentity_value M q x

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) :
    ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M) f = f :=
  ModuleObjCat.composeLinearFamily_id_left f

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) :
    ModuleObjCat.composeLinearFamily f (toUnit T ≫ ModuleObjCat.linearHomIdentity N) = f :=
  ModuleObjCat.composeLinearFamily_id_right f

example {T : C} (f₁ f₂ : T ⟶ ModuleObjCat.linearHom M N) (g : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily (lift f₁ f₂ ≫ ModuleObjCat.linearHomAdd M N) g =
      lift (ModuleObjCat.composeLinearFamily f₁ g) (ModuleObjCat.composeLinearFamily f₂ g) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.composeLinearFamily_add_left f₁ f₂ g

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (g₁ g₂ : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily f (lift g₁ g₂ ≫ ModuleObjCat.linearHomAdd N P) =
      lift (ModuleObjCat.composeLinearFamily f g₁) (ModuleObjCat.composeLinearFamily f g₂) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.composeLinearFamily_add_right f g₁ g₂

/-- Composing with the identity on both sides returns the family; the classified identity
evaluates every vector to itself. -/
example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x
      (ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M)
        (ModuleObjCat.composeLinearFamily f (toUnit T ≫ ModuleObjCat.linearHomIdentity N))) =
      ModuleObjCat.evaluationPoints M N x f := by
  rw [ModuleObjCat.composeLinearFamily_id_left, ModuleObjCat.composeLinearFamily_id_right]

end Ring

section Commutative

variable [MonoidalClosed C] [HasEqualizers C] {R : C} [CommRingObj R] {M N P : ModuleObjCat R}

example {T : C} (c : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N)
    (g : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily (lift c f ≫ ModuleObjCat.linearHomSMul M N) g =
      lift c (ModuleObjCat.composeLinearFamily f g) ≫ ModuleObjCat.linearHomSMul M P :=
  ModuleObjCat.composeLinearFamily_smul_left c f g

example {T : C} (c : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N)
    (g : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily f (lift c g ≫ ModuleObjCat.linearHomSMul N P) =
      lift c (ModuleObjCat.composeLinearFamily f g) ≫ ModuleObjCat.linearHomSMul M P :=
  ModuleObjCat.composeLinearFamily_smul_right c f g

/-- Scaling either factor by `c` scales the composite's value by `c`. -/
example {T : C} (c : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N)
    (g : T ⟶ ModuleObjCat.linearHom N P) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x
        (ModuleObjCat.composeLinearFamily (lift c f ≫ ModuleObjCat.linearHomSMul M N) g) =
      ModuleObjCat.evaluationPoints M P x
        (ModuleObjCat.composeLinearFamily f (lift c g ≫ ModuleObjCat.linearHomSMul N P)) := by
  rw [ModuleObjCat.composeLinearFamily_smul_left, ModuleObjCat.composeLinearFamily_smul_right]

end Commutative

section FixedObjects

variable {R : C} [RingObj R] {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M M) (ModuleObjCat.lawRhs M M)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]
  [HasEqualizer (ModuleObjCat.lawLhs N N) (ModuleObjCat.lawRhs N N)]

/-- Without Cartesian closed structure, both identity classifiers are units for a family. -/
example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) :
    ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M)
        (ModuleObjCat.composeLinearFamily f (toUnit T ≫ ModuleObjCat.linearHomIdentity N)) =
      f := by
  rw [ModuleObjCat.composeLinearFamily_id_right, ModuleObjCat.composeLinearFamily_id_left]

/-- The composite of the identity with itself evaluates every generalized vector to itself. -/
example {T : C} (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M M x
      (ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M)
        (toUnit T ≫ ModuleObjCat.linearHomIdentity M)) = x := by
  rw [ModuleObjCat.composeLinearFamily_value, ModuleObjCat.linearHomIdentity_value,
    ModuleObjCat.linearHomIdentity_value]

example : ModuleObjCat.linearHomIdentity M ≫ ModuleObjCat.linearHomι M M =
    MonoidalClosed.id M.X := ModuleObjCat.linearHomIdentity_linearHomι M

example : ModuleObjCat.linearHomComposition M N N ≫ ModuleObjCat.linearHomι M N =
    (ModuleObjCat.linearHomι M N ⊗ₘ ModuleObjCat.linearHomι N N) ≫
      MonoidalClosed.comp M.X N.X N.X := ModuleObjCat.linearHomComposition_linearHomι M N N

end FixedObjects

noncomputable section NoncommutativeTypes

open ModuleObjCat

@[instance_reducible]
private def typeRingObj (S : Type u) [Ring S] : RingObj (C := Type u) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2

local instance (S : Type u) [Ring S] : RingObj (C := Type u) S := typeRingObj S

private def rightFamily (S : Type u) [Ring S] (a : S) :
    LinearMapFamily PUnit (regular S) (regular S) :=
  LinearMapFamily.ofEvaluation _ _ _ (↾fun p : S × PUnit ↦ p.1 * a)
    (by
      ext p
      change (S × S) × PUnit at p
      change (p.1.1 + p.1.2) * a = p.1.1 * a + p.1.2 * a
      exact _root_.add_mul _ _ _)
    (by
      ext p
      change (S × S) × PUnit at p
      change (p.1.1 * p.1.2) * a = p.1.1 * (p.1.2 * a)
      exact _root_.mul_assoc _ _ _)

private def rightClassifier (S : Type u) [Ring S] (a : S) :
    PUnit ⟶ linearHom (regular S) (regular S) :=
  (homLinearMapFamilyEquiv _ _ _).symm (rightFamily S a)

private lemma rightClassifier_value (S : Type u) [Ring S] (a x : S) :
    evaluation (regular S) (regular S) (x, rightClassifier S a PUnit.unit) = x * a := by
  have h := homLinearMapFamilyEquiv_symm_evaluation _ (regular S) (regular S) (rightFamily S a)
  change ((regular S).X ◁ rightClassifier S a) ≫ evaluation (regular S) (regular S) =
    MonoidalClosed.uncurry (MonoidalClosed.curry
      (show S ⊗ PUnit ⟶ S from ↾fun p : S × PUnit ↦ p.1 * a)) at h
  rw [MonoidalClosed.uncurry_curry] at h
  exact types_congr_hom h (x, PUnit.unit)

private lemma composeClassifiers_value (S : Type u) [Ring S] (a b x : S) :
    evaluation (regular S) (regular S)
      (x, composeLinearFamily (rightClassifier S a) (rightClassifier S b) PUnit.unit) =
        (x * a) * b := by
  have hc := composeLinearFamily_value (rightClassifier S a) (rightClassifier S b)
    (↾fun _ : PUnit ↦ x)
  have hv := types_congr_hom hc PUnit.unit
  change evaluation (regular S) (regular S)
      (x, composeLinearFamily (rightClassifier S a) (rightClassifier S b) PUnit.unit) =
    evaluation (regular S) (regular S)
      (evaluation (regular S) (regular S) (x, rightClassifier S a PUnit.unit),
        rightClassifier S b PUnit.unit) at hv
  simpa only [rightClassifier_value] using hv

private lemma composition_ne_reversed (S : Type u) [Ring S] (a b : S) (h : a * b ≠ b * a) :
    composeLinearFamily (rightClassifier S a) (rightClassifier S b) ≠
      composeLinearFamily (rightClassifier S b) (rightClassifier S a) := by
  intro heq
  have hv := congrArg (fun f : PUnit ⟶ linearHom (regular S) (regular S) ↦
    evaluation (regular S) (regular S) ((1 : S), f PUnit.unit)) heq
  rw [composeClassifiers_value, composeClassifiers_value, one_mul, one_mul] at hv
  exact h hv

private abbrev IntegerEnd := Module.End Int (Int × Int)

private def upperRight : IntegerEnd where
  toFun p := (p.2, 0)
  map_add' := by intro p q; ext <;> simp
  map_smul' := by intro r p; ext <;> simp

private def lowerLeft : IntegerEnd where
  toFun p := (0, p.1)
  map_add' := by intro p q; ext <;> simp
  map_smul' := by intro r p; ext <;> simp

private lemma offDiagonal_noncommute : upperRight * lowerLeft ≠ lowerLeft * upperRight := by
  intro h
  have hv := congrArg (fun f : IntegerEnd ↦ f (1, 0)) h
  change ((1, 0) : Int × Int) = (0, 0) at hv
  exact (by decide : (1 : Int) ≠ 0) (congrArg Prod.fst hv)

/-- The elementary off-diagonal endomorphisms of `ℤ²` distinguish
first-then-second from second-then-first linear composition. -/
example :
    composeLinearFamily (rightClassifier IntegerEnd upperRight)
        (rightClassifier IntegerEnd lowerLeft) ≠
      composeLinearFamily (rightClassifier IntegerEnd lowerLeft)
        (rightClassifier IntegerEnd upperRight) :=
  composition_ne_reversed IntegerEnd upperRight lowerLeft offDiagonal_noncommute

/-- At the unit of the noncommutative ring, the first order has value `a*b`, not `b*a`. -/
example :
    evaluation (regular IntegerEnd) (regular IntegerEnd)
      ((1 : IntegerEnd), composeLinearFamily (rightClassifier IntegerEnd upperRight)
        (rightClassifier IntegerEnd lowerLeft) PUnit.unit) = upperRight * lowerLeft := by
  rw [composeClassifiers_value, one_mul]

example :
    evaluation (regular IntegerEnd) (regular IntegerEnd)
      ((1 : IntegerEnd), composeLinearFamily (rightClassifier IntegerEnd lowerLeft)
        (rightClassifier IntegerEnd upperRight) PUnit.unit) = lowerLeft * upperRight := by
  rw [composeClassifiers_value, one_mul]

end NoncommutativeTypes

end LinearHomModuleCompositionTest
