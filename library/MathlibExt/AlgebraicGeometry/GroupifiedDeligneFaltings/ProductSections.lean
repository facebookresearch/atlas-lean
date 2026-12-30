/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.GradedSections
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Probes

/-!
# Sections of products of fractional lines

In a Deligne–Faltings chart over a commutative monoid, clearing the product of two fraction
realizations multiplies their cleared local sections. This formula respects simultaneous
refinement of the two fractions.
-/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories
open Scheme.Modules
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P} {U : X.Opens}
variable {v w : Groupification P}

/-- The middle-four interchange reorders four local sections without changing their values. -/
lemma middleFour_elem {A B C F : X.Modules} (a : Γ(A, U)) (b : Γ(B, U)) (c : Γ(C, U)) (d : Γ(F,
    U)) :
    (middleFour A B C F).hom.app U (localTensor _ _ _ (localTensor _ _ _ a b) (localTensor _ _ _ c
      d)) =
      localTensor _ _ _ (localTensor _ _ _ a c) (localTensor _ _ _ b d) := by
  let bc := tensorSwap X B C
  let inner := (tensorAssociator X B C F).inv ≫ tensorMap bc.hom (𝟙 F) ≫
    (tensorAssociator X C B F).hom
  have inner_eq : inner.app U (localTensor _ _ U b (localTensor C F U c d)) =
      localTensor _ _ U c (localTensor B F U b d) := by
    have rotate := tensorAssociator_inv_apply_tmul X B C F (op U) b c d
    have swap := (tensorMap_elem bc.hom (𝟙 F) (localTensor B C U b c) d).trans
      (congrArg (fun z ↦ localTensor _ F U z d) (swap_elem b c))
    have step := (congrArg ((tensorMap bc.hom (𝟙 F)).app U) rotate).trans swap
    exact (congrArg ((tensorAssociator X C B F).hom.app U) step).trans
      (tensorAssociator_hom_apply_tmul X C B F (op U) c b d)
  have rotate := tensorAssociator_hom_apply_tmul X A B (moduleTensor X C F) (op U) a b
    (localTensor C F U c d)
  have swap := (tensorMap_elem (𝟙 A) inner a (localTensor _ _ U b (localTensor C F U c d))).trans
    (congrArg (localTensor A _ U a) inner_eq)
  have step := (congrArg ((tensorMap (𝟙 A) inner).app U) rotate).trans swap
  exact (congrArg ((tensorAssociator X A C (moduleTensor X B F)).inv.app U) step).trans
    (tensorAssociator_inv_apply_tmul X A C (moduleTensor X B F) (op U) a c (localTensor B F U b d))

/-- Clearing a product on a pure tensor multiplies the two cleared values. -/
lemma Realization.act_prod {r : Rep v} {s : Rep w} (H : Realization D r) (K : Realization D s)
    (x : Γ(H.line, U)) (y : Γ(K.line, U)) (a : Γ(D.module r.den, U)) (b : Γ(D.module s.den, U)) :
    (H.prod D K).act (localTensor _ _ _ x y) (mulElem D a b) = mulElem D (H.act x a) (K.act y
      b) := by
  have invMul : (D.multiplication r.den s.den).inv.app U (mulElem D a b) = localTensor _ _ _ a b :=
    congrArg (fun f : moduleTensor X (D.module r.den) (D.module s.den) ⟶ _ ↦ f.app U (localTensor
      _ _ _ a
      b))
      (D.multiplication r.den s.den).hom_inv_id
  let step := tensorMap (𝟙 (moduleTensor X H.line K.line)) (D.multiplication r.den s.den).inv
  have h₁ : step.app U (localTensor _ _ _ (localTensor _ _ _ x y) (mulElem D a b)) =
      localTensor _ _ _ (localTensor _ _ _ x y) (localTensor _ _ _ a b) :=
    (tensorMap_elem _ _ _ _).trans (congrArg (localTensor _ _ _ (localTensor _ _ _ x y)) invMul)
  have h₂ := (congrArg ((middleFour H.line K.line (D.module r.den) (D.module s.den)).hom.app U)
    h₁).trans
    (middleFour_elem x y a b)
  have h₃ := (congrArg ((tensorMap H.clear.hom K.clear.hom).app U) h₂).trans
    (tensorMap_elem H.clear.hom K.clear.hom (localTensor _ _ _ x a) (localTensor _ _ _ y b))
  exact congrArg ((D.multiplication r.num s.num).hom.app U) h₃

/-- Probe a chart module by products of local sections of two given factors. -/
def factorProbe {a b c : P} (h : a * b = c) : Probes (D.module c) :=
  ((Probes.leaf (D.module a)).pair (Probes.leaf (D.module b))).post
    (D.multiplication a b ≪≫ eqToIso (congrArg D.module h))

/-- The readout for a factorization of a label is the transported product of the sections. -/
lemma factor_read {a b c : P} (h : a * b = c) (x : Γ(D.module a, U)) (y : Γ(D.module b, U)) :
    (factorProbe (D := D) h).readout (U := U) (x, y) = push h x y := by
  unfold factorProbe
  erw [Probes.post_readout, Probes.pair_readout, Probes.leaf_readout, Probes.leaf_readout]
  rfl

/-- Refinement of two fractions induces a refinement of their product. -/
def prodArrow {r s : Rep v} {a b : Rep w} (i : r ⟶ s) (j : a ⟶ b) :
    prodRep r a ⟶ prodRep s b where
  factor := i.factor * j.factor
  num := by
    change (r.num * a.num) * (i.factor * j.factor) = s.num * b.num
    rw [← i.num, ← j.num]
    ac_rfl
  den := by
    change (r.den * a.den) * (i.factor * j.factor) = s.den * b.den
    rw [← i.den, ← j.den]
    ac_rfl

/-- Refining denominators commutes with forming their product. -/
lemma move_prod {r s : Rep v} {a b : Rep w} (i : r ⟶ s) (j : a ⟶ b)
    (d : Γ(D.module r.den, U)) (z : Γ(D.module i.factor, U))
    (e : Γ(D.module a.den, U)) (y : Γ(D.module j.factor, U)) :
    mulElem D (push i.den d z) (push j.den e y) = push (prodArrow i j).den (mulElem D d e)
      (mulElem D z y) := by
  apply tag_injective
  refine Eq.trans ?_ (tag_transport (prodArrow i j).den (mulElem D (mulElem D d e) (mulElem D z
    y))).symm
  change tag (mulElem D (push i.den d z) (push j.den e y)) =
    tag (mulElem D (mulElem D d e) (mulElem D z y))
  simp only [tag_mul, tag_push]; ac_rfl

/-- Clearing after product refinement agrees on local inputs with multiplying the individually
refined clearings. -/
lemma Realization.act_prod_along {r s : Rep v} {a b : Rep w} (H : Realization D r)
    (K : Realization D a) (i : r ⟶ s) (j : a ⟶ b) (x : Γ(H.line, U)) (y : Γ(K.line, U))
    (d : Γ(D.module r.den, U)) (z : Γ(D.module i.factor, U))
    (e : Γ(D.module a.den, U)) (q : Γ(D.module j.factor, U)) :
    ((H.prod D K).along (prodArrow i j)).act (localTensor _ _ _ x y) (mulElem D (push i.den d z)
      (push j.den e
      q)) =
      mulElem D ((H.along i).act x (push i.den d z)) ((K.along j).act y (push j.den e q)) := by
  let L := H.prod D K
  let F := (L.along (prodArrow i j)).act (localTensor _ _ _ x y)
  refine (congrArg F (move_prod i j d z e q)).trans ?_
  refine (L.act_along (prodArrow i j) (localTensor _ _ _ x y) (mulElem D d e) (mulElem D z
    q)).trans ?_
  refine Eq.trans ?_ (congrArg₂ (mulElem D) (H.act_along i x d z) (K.act_along j y e q)).symm
  refine (congrArg (fun n ↦ push (prodArrow i j).num n (mulElem D z q)) (H.act_prod K x y d
    e)).trans ?_
  apply tag_injective
  refine (tag_push (prodArrow i j).num _ _).trans ?_
  change tag (mulElem D (H.act x d) (K.act y e)) * tag (mulElem D z q) =
    tag (mulElem D (push i.num (H.act x d) z) (push j.num (K.act y e) q))
  simp only [tag_mul, tag_push]; ac_rfl

end FractionDescent
end
