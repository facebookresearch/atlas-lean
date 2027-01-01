/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The mixed-base compositor calculation generalizes the restriction calculation in
`Mathlib/CategoryTheory/Sites/Descent/IsPrestack.lean` (Mathlib).
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joël Riou, Christian Merten
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralStackGeometry

/-!
# Two-point comparisons from a represented diagonal

For a category-valued pseudofunctor, the comparison of two points records a morphism between
their pullbacks. If the Hom presheaf over the product of the bases is representable, its
representing object over the second base represents the comparison presheaf. In a groupoid
fibre every such morphism is an isomorphism.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace PointComparison
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry.GeneralStackGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u
variable {D : Type (u + 1)} [Category.{u} D]
variable (F : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{u, u + 1})
/-- The fibre category over one parameter. -/
abbrev fib (V : D) := F.obj (.mk (op V))
/-- Reindexing along a parameter morphism. -/
abbrev pb {V W : D} (p : V ⟶ W) := (F.map p.op.toLoc).toFunctor
variable {T U P : D} (l : P ⟶ U) (r : P ⟶ T) (x : fib F U) (y : fib F T)

/-- Express a comparison between direct pullbacks as a Hom in the diagonal over `P`. -/
def regroup {V : D} (v : V ⟶ P) (a : V ⟶ U) (b : V ⟶ T) (ha : v ≫ l = a) (hb : v ≫ r = b) :
    ((pb F a).obj x ⟶ (pb F b).obj y) ≃
      ((pb F v).obj ((pb F l).obj x) ⟶ (pb F v).obj ((pb F r).obj y)) :=
  Iso.homCongr ((Cat.Hom.toNatIso (F.mapComp' l.op.toLoc v.op.toLoc a.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ha]))).app x)
    ((Cat.Hom.toNatIso (F.mapComp' r.op.toLoc v.op.toLoc b.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hb]))).app y)

/-- Regrouping commutes with further restriction, even when the two projections differ. -/
lemma regroup_pull {V W : D} (v : V ⟶ P) (a : V ⟶ U) (b : V ⟶ T) (ha : v ≫ l = a)
    (hb : v ≫ r = b) (φ : (pb F a).obj x ⟶ (pb F b).obj y)
    (k : W ⟶ V) (w : W ⟶ P) (hw : k ≫ v = w) (a' : W ⟶ U) (b' : W ⟶ T)
    (ha' : k ≫ a = a') (hb' : k ≫ b = b') :
    regroup F l r x y w a' b' (by rw [← hw, Category.assoc, ha, ha'])
      (by rw [← hw, Category.assoc, hb, hb']) (pullHom φ k a' b' ha' hb') =
        pullHom (regroup F l r x y v a b ha hb φ) k w w hw hw := by
  subst a b w a' b'
  simp only [regroup, Iso.homCongr_apply, Iso.app_inv, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Cat.Hom.toNatIso_inv, pullHom, Functor.map_comp, Category.assoc]
  erw [F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app_assoc l.op.toLoc v.op.toLoc k.op.toLoc
    _ _ _ rfl rfl (congrArg (fun q : W ⟶ U ↦ q.op.toLoc) (Category.assoc k v l)),
    F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app r.op.toLoc v.op.toLoc k.op.toLoc
    _ _ _ rfl rfl rfl]
  rfl

section Product
variable [HasBinaryProduct U T]

/-- The pair of test morphisms as an object over the product. -/
abbrev pair {V : Over T} (a : V.left ⟶ U) : Over (U ⨯ T) :=
  Over.mk (prod.lift a V.hom)

variable (Q : Over (U ⨯ T))

/-- Forget the factorization through the product of parameter schemes. -/
def join {V : Over T} (p : Σ a : V.left ⟶ U, pair a ⟶ Q) :
    V ⟶ (Over.map prod.snd).obj Q :=
  Over.homMk p.2.left (by
    change p.2.left ≫ Q.hom ≫ prod.snd = V.hom
    rw [← Category.assoc, Over.w p.2]; exact prod.lift_snd _ _)

/-- The point lifted through the product and the scheme map over the second base determine one
another. -/
lemma join_bijective (V : Over T) : Function.Bijective (join Q (V := V)) := by
  constructor
  · rintro ⟨a, f⟩ ⟨b, g⟩ he
    have hl : f.left = g.left := congrArg Over.Hom.left he
    have hh : (pair a).hom = (pair b).hom := (Over.w f).symm.trans
      ((congrArg (· ≫ Q.hom) hl).trans (Over.w g))
    have hab : a = b := by simpa only [pair, Over.mk_hom, prod.lift_fst] using hh =≫ prod.fst
    subst b
    exact congrArg (Sigma.mk a) (Over.OverMorphism.ext hl)
  · intro k
    let a := k.left ≫ Q.hom ≫ prod.fst
    have hk : k.left ≫ Q.hom = (pair (V := V) a).hom := by
      apply prod.hom_ext
      · rw [Category.assoc]; exact (prod.lift_fst _ _).symm
      · rw [Category.assoc]; exact (Over.w k).trans (prod.lift_snd _ _).symm
    exact ⟨⟨a, Over.homMk k.left hk⟩, Over.OverMorphism.ext rfl⟩

/-- The diagonal Hom presheaf over the product of the two parameters. -/
abbrev diagonal := F.presheafHom ((pb F (prod.fst (X := U) (Y := T))).obj x)
  ((pb F (prod.snd (X := U) (Y := T))).obj y)

variable (d : (diagonal F x y).RepresentableBy Q)

/-- With the diagonal represented over the product of the two bases, the same scheme over
the second base represents their point comparison. -/
def comparisonEquiv (V : Over T) : (pointComparisonPresheaf F x y).obj (op V) ≃
    (V ⟶ (Over.map prod.snd).obj Q) :=
  (Equiv.sigmaCongrRight fun a ↦
    (regroup F prod.fst prod.snd x y (pair (V := V) a).hom a V.hom (prod.lift_fst ..)
      (prod.lift_snd ..)).trans d.homEquiv.symm).trans (Equiv.ofBijective _ (join_bijective Q V))

/-- The scheme-valued point of the comparison restricts by precomposition. -/
lemma comparisonEquiv_map {V W : Over T} (k : W ⟶ V) (z : (pointComparisonPresheaf F x y).obj
    (op V)) :
    comparisonEquiv F x y Q d W ((pointComparisonPresheaf F x y).map k.op z) =
      k ≫ comparisonEquiv F x y Q d V z := by
  obtain ⟨a, φ⟩ := z
  let v := pair (V := V) a
  let w := pair (V := W) (k.left ≫ a)
  have comm : k.left ≫ v.hom = w.hom := by
    apply prod.hom_ext
    · rw [Category.assoc, show v.hom ≫ prod.fst = a from prod.lift_fst ..]
      exact (prod.lift_fst ..).symm
    · rw [Category.assoc, show v.hom ≫ prod.snd = V.hom from prod.lift_snd .., Over.w k]
      exact (prod.lift_snd ..).symm
  let j : w ⟶ v := Over.homMk k.left comm
  let t := regroup F prod.fst prod.snd x y v.hom a V.hom (prod.lift_fst ..) (prod.lift_snd ..) φ
  let t' := regroup F prod.fst prod.snd x y w.hom (k.left ≫ a) W.hom (prod.lift_fst ..)
    (prod.lift_snd ..) (pullHom φ k.left (k.left ≫ a) W.hom rfl (Over.w k))
  have ht : t' = (diagonal F x y).map j.op t :=
    regroup_pull F prod.fst prod.snd x y v.hom a V.hom (prod.lift_fst ..) (prod.lift_snd ..)
      φ k.left w.hom comm _ _ rfl (Over.w k)
  have h : d.homEquiv.symm t' = j ≫ d.homEquiv.symm t := by
    apply d.homEquiv.injective
    rw [d.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ht]
  have hh := congrArg (fun q : w ⟶ Q ↦ q.left) h
  exact Over.OverMorphism.ext hh

/-- If `Q` represents morphisms between the two pullbacks on `U × T`, its composite with the
projection to `T` represents the point-comparison presheaf. -/
def comparisonRepresentableBy :
    (pointComparisonPresheaf F x y).RepresentableBy ((Over.map prod.snd).obj Q) where
  homEquiv {V} := (comparisonEquiv F x y Q d V).symm
  homEquiv_comp {V W} f g := by
    apply (comparisonEquiv F x y Q d V).injective
    rw [Equiv.apply_symm_apply, comparisonEquiv_map, Equiv.apply_symm_apply]

end Product

end PointComparison
end AlgebraicGeometry.RootStackArtin
