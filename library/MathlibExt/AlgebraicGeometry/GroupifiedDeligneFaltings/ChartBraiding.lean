/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Samples

/-!
# Associativity and symmetry for products of fraction representatives

For realizations of fractions in a Deligne–Faltings chart, the native tensor associator and
symmetry on module sheaves are normalized comparisons between the corresponding product
realizations.
-/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories Scheme.Modules
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P} {U : X.Opens}
variable {v w z : Groupification P} {r : Rep v} {s : Rep w} {t : Rep z}

/-- The native associator compares the left- and right-associated product realizations. -/
lemma Tracks.associator (H : Realization D r) (K : Realization D s) (N : Realization D t) :
    Tracks ((H.prod D K).prod D N) (H.prod D (K.prod D N)) (tensorAssociator X H.line K.line
      N.line).hom := by
  apply Tracks.by_samples ((H.prod D K).prod D N) (H.prod D (K.prod D N))
    (mul_assoc r.num s.num t.num) (mul_assoc r.den s.den t.den) (tensorAssociator X H.line K.line
      N.line).hom
    (((Samples.leaf H.line).pair (.leaf K.line)).pair (.leaf N.line))
    (((Samples.leaf (D.module r.den)).prod (.leaf (D.module s.den))).prod (.leaf (D.module t.den)))
  rintro U ⟨⟨x, y⟩, z⟩ ⟨⟨i, j⟩, k⟩
  have den := (congrArg (transport D (mul_assoc r.den s.den t.den)) (mulElem_assoc D i j k)).trans
    (untransport D (mul_assoc r.den s.den t.den).symm _)
  have lhs := congrArg₂ (H.prod D (K.prod D N)).act
    (tensorAssociator_hom_apply_tmul X H.line K.line N.line (op U) x y z) den
  have mid := (H.act_prod (K.prod D N) x (localTensor _ _ _ y z) i (mulElem D j k)).trans
    (congrArg (mulElem D (H.act x i)) (K.act_prod N y z j k))
  have rhs := ((H.prod D K).act_prod N (localTensor _ _ _ x y) z (mulElem D i j) k).trans
    (congrArg (fun a ↦ mulElem D a (N.act z k)) (H.act_prod K x y i j))
  exact (congrArg tag (lhs.trans mid)).trans (((mul_assoc (tag (H.act x i)) (tag (K.act y j))
    (tag (N.act z k))).symm).trans (congrArg tag rhs.symm))

/-- The native braiding compares the product realization with its reversed product. -/
lemma Tracks.swap (H : Realization D r) (K : Realization D s) :
    Tracks (H.prod D K) (K.prod D H) (tensorSwap X H.line K.line).hom := by
  apply Tracks.by_samples (H.prod D K) (K.prod D H) (mul_comm r.num s.num) (mul_comm r.den s.den)
    (tensorSwap X H.line K.line).hom ((Samples.leaf H.line).pair (.leaf K.line))
    ((Samples.leaf (D.module r.den)).prod (.leaf (D.module s.den)))
  rintro U ⟨x, y⟩ ⟨a, b⟩
  have den := (congrArg (transport D (mul_comm r.den s.den)) (mulElem_comm D a b)).trans
    (untransport D (mul_comm r.den s.den).symm _)
  have h := congrArg₂ (K.prod D H).act (swap_elem x y) den
  exact (congrArg tag (h.trans (K.act_prod H y x b a))).trans
    ((mul_comm (tag (K.act y b)) (tag (H.act x a))).trans (congrArg tag (H.act_prod K x y a
      b).symm))

end FractionDescent
end
