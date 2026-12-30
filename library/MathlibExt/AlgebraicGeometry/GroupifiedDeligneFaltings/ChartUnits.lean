/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Samples

/-!
# Positive multiplication and unitality for fractional realizations

For fraction realizations in a Deligne–Faltings chart over a commutative monoid, the original
positive multiplication and both tensor unitors give normalized comparisons. No trivialization of
a nonunit chart line is assumed.
-/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories Scheme.Modules
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P} {U : X.Opens}
variable {v : Groupification P} {r : Rep v}

/-- Clearing a denominator is linear in the local denominator section. -/
lemma Realization.act_smul_right (H : Realization D r) (a : Γ(X, U)) (x : Γ(H.line, U))
    (d : Γ(D.module r.den, U)) :
    H.act x (a • d) = a • H.act x d := by
  let i := ((moduleAdjunction X).unit.app (H.line.val ⊗ (D.module r.den).val)).app' (op U)
  have eq : localTensor _ _ _ x (a • d) = a • localTensor _ _ _ x d :=
    (congrArg i (TensorProduct.tmul_smul (R := Γ(X, U)) a x d)).trans (i.hom.map_smul _ _)
  exact (congrArg (H.clear.hom.app U) eq).trans (H.clear.hom.app_smul _ _)

private lemma mul_one_left {a : P} (e : Γ(D.module 1, U)) (x : Γ(D.module a, U)) :
    transport D (one_mul a) (mulElem D e x) = unitValue D e • x :=
  tag_injective ((tag_transport (one_mul a) _).trans (tag_one_action e x))

private lemma mul_one_right {a : P} (x : Γ(D.module a, U)) (e : Γ(D.module 1, U)) :
    transport D (mul_one a) (mulElem D x e) = unitValue D e • x :=
  tag_injective ((tag_transport (mul_one a) _).trans ((mul_comm (tag x) (tag e)).trans
    (tag_one_action e x)))

/-- The chart multiplication compares the product of two positive realizations with their positive
product. -/
lemma Tracks.pos_mul (a b : P) : Tracks ((posReal D a).prod D (posReal D b))
    (posReal D (a * b)) (D.multiplication a b).hom := by
  let one := Samples.leaf (D.module (1 : P))
  apply Tracks.by_samples ((posReal D a).prod D (posReal D b)) (posReal D (a * b)) rfl (one_mul
    (1 : P)) (D.multiplication a b).hom
    ((Samples.leaf (D.module a)).pair (.leaf (D.module b))) (one.prod (D := D) one)
  rintro U ⟨x, y⟩ ⟨d, e⟩
  change Γ(D.module a, U) at x
  change Γ(D.module b, U) at y
  change Γ(D.module 1, U) at d e
  refine (tag_pos_act (D := D) (a * b) (mulElem D x y) (transport D (one_mul (1 : P)) (mulElem D d
    e))).trans ?_
  refine Eq.trans ?_ (congrArg tag ((posReal D a).act_prod (posReal D b) x y d e).symm)
  change tag (mulElem D x y) * tag (transport D (one_mul (1 : P)) (mulElem D d e)) =
    tag (mulElem D ((posReal D a).act x d) ((posReal D b).act y e))
  simp only [tag_mul, tag_transport, tag_pos_act]; ac_rfl

private lemma unit_pair_action (H : Realization D r) (e b : Γ(D.module 1, U)) (x : Γ(H.line, U))
    (d : Γ(D.module r.den, U)) :
    tag (H.act (unitValue D e • x) (unitValue D b • d)) = tag e * (tag b * tag (H.act x d)) := by
  refine (congrArg tag (H.act_smul _ x _)).trans ((tag_one_action e _).symm.trans ?_)
  exact congrArg (tag e * ·) ((congrArg tag (H.act_smul_right _ x d)).trans (tag_one_action b
    _).symm)

/-- The chart unit followed by the left unitor compares a positive unit product with its other
factor. -/
lemma Tracks.pos_left_unit (H : Realization D r) :
    Tracks ((posReal D 1).prod D H) H (tensorMap D.unit.hom (𝟙 H.line) ≫ (tensorLeftUnit X
      H.line).hom) := by
  apply Tracks.by_samples ((posReal D 1).prod D H) H (one_mul r.num) (one_mul r.den) _
    ((Samples.leaf (D.module 1)).pair (.leaf H.line)) ((Samples.leaf (D.module 1)).prod (.leaf
      (D.module r.den)))
  rintro U ⟨e, x⟩ ⟨b, d⟩
  change Γ(D.module 1, U) at e b
  change Γ(H.line, U) at x
  change Γ(D.module r.den, U) at d
  have hx := (congrArg ((tensorLeftUnit X H.line).hom.app U) (tensorMap_elem D.unit.hom (𝟙 H.line)
    e x)).trans (leftUnit_elem (unitValue D e) x)
  refine (congrArg tag (congrArg₂ H.act hx (mul_one_left b d))).trans ((unit_pair_action H e b x
    d).trans ?_)
  refine Eq.trans ?_ (congrArg tag ((posReal D 1).act_prod H e x b d).symm)
  change tag e * (tag b * tag (H.act x d)) = tag ((posReal D 1).act e b) * tag (H.act x d)
  rw [tag_pos_act (D := D) 1 e b, mul_assoc]

/-- The chart unit followed by the right unitor compares a product with a positive right unit to
its other factor. -/
lemma Tracks.pos_right_unit (H : Realization D r) :
    Tracks (H.prod D (posReal D 1)) H (tensorMap (𝟙 H.line) D.unit.hom ≫ (tensorRightUnit X
      H.line).hom) := by
  apply Tracks.by_samples (H.prod D (posReal D 1)) H (mul_one r.num) (mul_one r.den) _
    ((Samples.leaf H.line).pair (.leaf (D.module 1))) ((Samples.leaf (D.module r.den)).prod (.leaf
      (D.module 1)))
  rintro U ⟨x, e⟩ ⟨d, b⟩
  change Γ(D.module 1, U) at e b
  change Γ(H.line, U) at x
  change Γ(D.module r.den, U) at d
  have hx := (congrArg ((tensorRightUnit X H.line).hom.app U) (tensorMap_elem (𝟙 H.line)
    D.unit.hom x e)).trans (rightUnit_elem x (unitValue D e))
  refine (congrArg tag (congrArg₂ H.act hx (mul_one_right d b))).trans ((unit_pair_action H e b x
    d).trans ?_)
  refine Eq.trans ?_ (congrArg tag (H.act_prod (posReal D 1) x e d b).symm)
  change tag e * (tag b * tag (H.act x d)) = tag (H.act x d) * tag ((posReal D 1).act e b)
  rw [tag_pos_act]; ac_rfl

end FractionDescent
end
