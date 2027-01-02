/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFEtaleGeneratorGerms

/-!
# Common refinements of pointed étale charts

Use filtered colimits for equality of labels and cofilteredness of neighborhoods for
equalities of the underlying chart maps.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

open Scheme (pointSmallEtale)

variable {X T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Point

variable (Φ : GrothendieckTopology.Point.{u} T.smallEtaleTopology)
  {U V : T.Etale}

/-- For two sections of a monoid sheaf with equal germs at specified lifts of a point of the
small étale site, a common refinement admits a lift projecting to both chosen lifts on which the
two restricted sections agree, by `Limits.IsColimit.eq_iff`. -/
theorem common_label (A : MonoidSheaf T) (u : Φ.fiber.obj U) (v : Φ.fiber.obj V)
    (x : A.obj.obj (op U)) (y : A.obj.obj (op V))
    (h : Φ.toPresheafFiber U u A.obj x = Φ.toPresheafFiber V v A.obj y) :
    ∃ (W : T.Etale) (i : W ⟶ U) (j : W ⟶ V) (w : Φ.fiber.obj W),
      Φ.fiber.map i w = u ∧ Φ.fiber.map j w = v ∧ A.obj.map i.op x = A.obj.map j.op y := by
  obtain ⟨W, i, j, e⟩ := ((colimit.isColimit
    ((Functor.Elements.π Φ.fiber).op ⋙ A.obj)).eq_iff
      (i := op (Φ.fiber.elementsMk U u)) (j := op (Φ.fiber.elementsMk V v))
      (xi := x) (xj := y)).mp h
  exact ⟨W.unop.1, i.unop.1, j.unop.1, W.unop.2, i.unop.2, j.unop.2, e⟩

/-- If two chart arrows agree on a chosen lift of a point of the small étale site, they become
equal after a refinement admitting a lift projecting to that chosen lift, by
`IsCofilteredOrEmpty.cone_maps`. -/
theorem equalize (i j : V ⟶ U) (v : Φ.fiber.obj V)
    (e : Φ.fiber.map i v = Φ.fiber.map j v) :
    ∃ (W : T.Etale) (k : W ⟶ V) (w : Φ.fiber.obj W), Φ.fiber.map k w = v ∧ k ≫ i = k ≫ j := by
  let a := Φ.fiber.elementsMk V v
  let b := Φ.fiber.elementsMk U (Φ.fiber.map j v)
  obtain ⟨W, k, h⟩ := IsCofilteredOrEmpty.cone_maps (C := Φ.fiber.Elements)
    (⟨i, e⟩ : a ⟶ b) ⟨j, rfl⟩
  exact ⟨W.1, k.1, W.2, k.2, congrArg (fun r => r.1) h⟩

end Point

variable (s : Spec (.of Ω) ⟶ T) (f : T ⟶ X) [HasInverseImage f] (A : MonoidSheaf X)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For a geometric point `s` of `T`, a chosen
lift `v` to `V`, and a label of the pulled-back monoid sheaf on `V`, there is an étale
refinement with a lift mapping to `v` on which the label is the restriction of a generator along
a map to a base-changed source chart. -/
theorem pointed_generator {V : T.Etale} (v : (pointSmallEtale s).fiber.obj V)
    (b : ((monoidPullback f).obj A).obj.obj (op V)) :
    ∃ (U : X.Etale) (x : A.obj.obj (op U)) (W : T.Etale) (i : W ⟶ V)
        (j : W ⟶ (etaleBaseChange f).obj U) (w : (pointSmallEtale s).fiber.obj W),
      (pointSmallEtale s).fiber.map i w = v ∧
      ((monoidPullback f).obj A).obj.map i.op b =
        ((monoidPullback f).obj A).obj.map j.op (generator f A U x) := by
  let B := (monoidPullback f).obj A
  obtain ⟨U, u, x, h⟩ := exists_generator_germ s f A
    ((pointSmallEtale s).toPresheafFiber V v B.obj b)
  obtain ⟨W, i, j, w, hi, _, e⟩ := common_label (pointSmallEtale s) B v
    (liftEquiv s f U u) b (generator f A U x) h.symm
  exact ⟨U, x, W, i, j, w, hi, e⟩

variable {V : T.Etale} {U R D : X.Etale}

omit [HasInverseImage f] in
/-- Realize a simultaneous pointed lift to a source refinement by actual maps on a
smaller target neighborhood, making both triangles commute. -/
private theorem realize_pair (v : (pointSmallEtale s).fiber.obj V)
    (a : V ⟶ (etaleBaseChange f).obj U) (b : V ⟶ (etaleBaseChange f).obj R)
    (r : D ⟶ U) (t : D ⟶ R) (d : (pointSmallEtale (s ≫ f)).fiber.obj D)
    (ha : (pointSmallEtale (s ≫ f)).fiber.map r d =
      projectLift s f U ((pointSmallEtale s).fiber.map a v))
    (hb : (pointSmallEtale (s ≫ f)).fiber.map t d =
      projectLift s f R ((pointSmallEtale s).fiber.map b v)) :
    ∃ (W : T.Etale) (i : W ⟶ V) (j : W ⟶ (etaleBaseChange f).obj D)
        (w : (pointSmallEtale s).fiber.obj W),
      (pointSmallEtale s).fiber.map i w = v ∧
      i ≫ a = j ≫ (etaleBaseChange f).map r ∧ i ≫ b = j ≫ (etaleBaseChange f).map t := by
  let Φ := pointSmallEtale s
  let F := etaleBaseChange f
  obtain ⟨Y, ⟨i, hi⟩, ⟨j, hj⟩, _⟩ := IsCofilteredOrEmpty.cone_objs
    (Φ.fiber.elementsMk V v) (Φ.fiber.elementsMk (F.obj D) (liftEquiv s f D d))
  have h₁ : Φ.fiber.map (i ≫ a) Y.2 = Φ.fiber.map (j ≫ F.map r) Y.2 := by
    rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hi, hj]
    exact ((liftEquiv_map s f r d).trans ((congrArg (liftEquiv s f U) ha).trans
      ((liftEquiv s f U).apply_symm_apply _))).symm
  have h₂ : Φ.fiber.map (i ≫ b) Y.2 = Φ.fiber.map (j ≫ F.map t) Y.2 := by
    rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hi, hj]
    exact ((liftEquiv_map s f t d).trans ((congrArg (liftEquiv s f R) hb).trans
      ((liftEquiv s f R).apply_symm_apply _))).symm
  obtain ⟨W, k, w, hk, e⟩ := equalize Φ _ _ _ h₁
  obtain ⟨W', l, w', hl, e'⟩ := equalize Φ (k ≫ i ≫ b) (k ≫ j ≫ F.map t) w (by
    rw [Functor.map_comp, Functor.map_comp Φ.fiber k, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hk, h₂])
  refine ⟨W', l ≫ k ≫ i, l ≫ k ≫ j, w', ?_, ?_, ?_⟩
  · rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hl, hk, hi]
  · simp only [Category.assoc, e]
    rfl
  · simpa only [Category.assoc] using e'

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Suppose two generators have equal restrictions
along maps from `V` to their base-changed charts. Given a lift `v` of a geometric point `s` of
`T` to `V`, there is a common source refinement on which the source labels agree and a target
refinement with a lift projecting to `v`. Both given maps then factor through one map to the
base change of that source refinement. -/
theorem pointed_common (v : (pointSmallEtale s).fiber.obj V)
    (a : V ⟶ (etaleBaseChange f).obj U) (b : V ⟶ (etaleBaseChange f).obj R)
    (x : A.obj.obj (op U)) (y : A.obj.obj (op R))
    (e : ((monoidPullback f).obj A).obj.map a.op (generator f A U x) =
      ((monoidPullback f).obj A).obj.map b.op (generator f A R y)) :
    ∃ (D : X.Etale) (r : D ⟶ U) (t : D ⟶ R),
      A.obj.map r.op x = A.obj.map t.op y ∧
      ∃ (W : T.Etale) (i : W ⟶ V) (j : W ⟶ (etaleBaseChange f).obj D)
        (w : (pointSmallEtale s).fiber.obj W),
        (pointSmallEtale s).fiber.map i w = v ∧
        i ≫ a = j ≫ (etaleBaseChange f).map r ∧ i ≫ b = j ≫ (etaleBaseChange f).map t := by
  let Φ := pointSmallEtale s
  let Ψ := pointSmallEtale (s ≫ f)
  let u := (liftEquiv s f U).symm (Φ.fiber.map a v)
  let z := (liftEquiv s f R).symm (Φ.fiber.map b v)
  have h : Ψ.toPresheafFiber U u A.obj x = Ψ.toPresheafFiber R z A.obj y := by
    apply (ConcreteCategory.bijective_of_isIso (germIso s f A).hom).1
    dsimp only [Ψ, u, z, Φ]
    rw [germIso_generator, germIso_generator, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← GrothendieckTopology.Point.toPresheafFiber_w_apply,
      ← GrothendieckTopology.Point.toPresheafFiber_w_apply, e]
  obtain ⟨D, r, t, d, hr, ht, hx⟩ := common_label Ψ A u z x y h
  exact ⟨D, r, t, hx, realize_pair s f v a b r t d hr ht⟩

end MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
