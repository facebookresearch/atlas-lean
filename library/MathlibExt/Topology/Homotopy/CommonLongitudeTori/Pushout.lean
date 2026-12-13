/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.FigureEightProductClasses
public import MathlibExt.Topology.Homotopy.CommonLongitudeTori.Rose
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality

/-! # Two tori with their longitudes identified -/

public noncomputable section
open Function Set Topology TopCat CategoryTheory Limits FundamentalGroup ContinuousMap
namespace CommonLongitude
local notation "Rose" => CyclicWedgeCover.base (0 : UnitAddCircle)

/- The attaching circle is the first factor in both tori. -/
@[expose] def seam : TopCat.of UnitAddCircle ⟶ TopCat.of (UnitAddCircle × UnitAddCircle) :=
  ofHom ((ContinuousMap.id UnitAddCircle).prodMk (.const UnitAddCircle 0))

@[expose] def piece (k : Bool) : TopCat.of (UnitAddCircle × UnitAddCircle) ⟶
    TopCat.of (UnitAddCircle × Rose) := ofHom (PetalProduct.sheet k)

/-- **Gluing two tori along corresponding longitudes leaves a common circle factor.**
Identify $(s,0)$ in the first torus with $(s,0)$ in the second for every circle point $s$.
The product of the longitude circle with the coordinate figure eight is a pushout in
topological spaces. Each torus maps by the identity on the longitude and by inclusion
of its own lobe on the other circle. The two maps agree along the specified circle.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.2, Exercise 8, printed p. 53. -/
theorem isPushout_pieces : IsPushout seam seam (piece false) (piece true) := by
  have sq : CommSq seam seam (piece false) (piece true) := ⟨rfl⟩
  apply IsPushout.of_isColimit' sq
  apply PushoutCocone.isColimitAux'; intro c
  let flipMap (f : TopCat.of (UnitAddCircle × UnitAddCircle) ⟶ c.pt) :=
    (f.hom.comp (ContinuousMap.ofClass (Homeomorph.prodComm _ _))).curry
  have glue := CyclicWedgeCover.base_gluing (0 : UnitAddCircle) isClosed_singleton
    (flipMap c.inl) (flipMap c.inr) (by ext x; exact ConcreteCategory.congr_hom c.condition x)
  let v := glue.exists.choose
  have hv := glue.exists.choose_spec
  let d : TopCat.of (UnitAddCircle × Rose) ⟶ c.pt := ofHom
    (v.uncurry.comp (ContinuousMap.ofClass (Homeomorph.prodComm _ _)))
  have first (z : UnitAddCircle × UnitAddCircle) : d (piece false z) = c.inl z :=
    DFunLike.congr_fun (hv.1 z.2) z.1
  have second (z : UnitAddCircle × UnitAddCircle) : d (piece true z) = c.inr z :=
    DFunLike.congr_fun (hv.2 z.2) z.1
  refine ⟨d, TopCat.hom_ext (ContinuousMap.ext first), TopCat.hom_ext (ContinuousMap.ext second),?_⟩
  intro m l r; apply TopCat.hom_ext; apply ContinuousMap.ext
  rintro ⟨x,⟨⟨a,b⟩,h⟩⟩; rcases h with h|h
  · change a = 0 at h; subst a
    exact (ConcreteCategory.congr_hom r (x,b)).trans (second _).symm
  · change b = 0 at h; subst b
    exact (ConcreteCategory.congr_hom l (x,a)).trans (first _).symm

/-- **Two tori glued along a longitude form a circle times a figure eight.**
The homeomorphism carries both canonical torus maps to their marked product inclusions,
so it retains which circle was identified and which two circle directions remain separate.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.2, Exercise 8, printed p. 53. -/
def productModel : (pushout seam seam : TopCat) ≃ₜ (UnitAddCircle × Rose) :=
  TopCat.homeoOfIso isPushout_pieces.isoPushout.symm

@[simp] lemma model_inl (z : UnitAddCircle × UnitAddCircle) :
    productModel (pushout.inl seam seam z) = (z.1, lobe false z.2) :=
  ConcreteCategory.congr_hom isPushout_pieces.inl_isoPushout_inv z
@[simp] lemma model_inr (z : UnitAddCircle × UnitAddCircle) :
    productModel (pushout.inr seam seam z) = (z.1, lobe true z.2) :=
  ConcreteCategory.congr_hom isPushout_pieces.inr_isoPushout_inv z

/- Use the product and projection laws on arrows of the fundamental groupoid. -/
private def prodGroup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x,y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun p := (.of (Path.Homotopic.projLeft p.asHom),.of (Path.Homotopic.projRight p.asHom))
  invFun q := .of (Path.Homotopic.prod q.1.asHom q.2.asHom)
  left_inv p := End.ext (Path.Homotopic.prod_projLeft_projRight p.asHom)
  right_inv _ := Prod.ext (End.ext (Path.Homotopic.projLeft_prod ..))
    (End.ext (Path.Homotopic.projRight_prod ..))
  map_mul' a b := Prod.ext ((FundamentalGroup.map .fst (x,y)).map_mul a b)
    ((FundamentalGroup.map .snd (x,y)).map_mul a b)

/- The marked point is the same on both tori, not a point chosen up to a path. -/
def origin : (pushout seam seam : TopCat) := pushout.inl seam seam (0, 0)
private lemma origin_model : productModel origin = (0, vertex) :=
  (model_inl (0, 0)).trans (Prod.ext rfl (lobe_zero false))

/-- **The fundamental group of two tori with common longitude is a product with a free group.**
With basepoint on the identified circle, the fundamental group is the direct product of
an infinite cyclic group and the free group on two generators. The longitude winding
is the cyclic coordinate, and one positive turn around each torus's meridian gives its
own free generator.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.2, Exercise 8, printed p. 53. The markings use the two positive circle windings. -/
def coordinates : FundamentalGroup (pushout seam seam : TopCat) origin ≃*
    Multiplicative ℤ × FreeGroup Bool :=
  ((mulEquivOfHomeomorphAt productModel origin (0, vertex) origin_model).trans
    (prodGroup _ _)).trans ((AddCircle.windingNumberIso (p := 1) 0).prodCongr roseCoordinates)

/- The two canonical maps from the marked tori to the actual pushout. -/
def torusMap (k : Bool) : C(UnitAddCircle × UnitAddCircle, (pushout seam seam : TopCat)) :=
  if k then (pushout.inr seam seam).hom else (pushout.inl seam seam).hom

lemma productModel_torusMap (k : Bool) (z : UnitAddCircle × UnitAddCircle) :
    productModel (torusMap k z) = (z.1,lobe k z.2) := by
  cases k with
  | false => exact model_inl z
  | true => exact model_inr z

lemma torusMap_zero (k : Bool) : torusMap k (0, 0) = origin := by
  apply productModel.injective; rw [productModel_torusMap, origin_model, lobe_zero]

private lemma eval_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z} (f : C(X, Y)) (g : C(Y, Z)) (j : C(X, Z)) (hf : f x = y)
    (hg : g y = z) (hj : j x = z) (eq : g.comp f = j) (a : FundamentalGroup X x) :
    mapOfEq g hg (mapOfEq f hf a) = mapOfEq j hj a := by
  subst j; exact (DFunLike.congr_fun (mapOfEq_comp f g hf hg hj) a).symm

/-- **Both torus inclusions preserve the longitude and distinguish their meridians.**
For a loop in either torus, let $m$ be its winding in the common circle coordinate and
$n$ its winding in the other coordinate. Its image in the glued space has coordinates
$(m,a^n)$ from the first torus and $(m,b^n)$ from the second, where $a,b$ are the two
free generators. In particular the two longitude loops agree, while the meridians land
in different free factors.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.2, Exercise 8, printed p. 53. -/
theorem coordinates_torusMap (k : Bool)
    (g : FundamentalGroup (UnitAddCircle × UnitAddCircle) (0, 0)) :
    coordinates (mapOfEq (torusMap k) (torusMap_zero k) g) =
      ((AddCircle.windingNumberIso (p := 1) 0) (FundamentalGroup.map .fst (0, 0) g),
        FreeGroup.of k ^ AddCircle.windingNumber (FundamentalGroup.map .snd (0, 0) g)) := by
  let P := productModel.toHomotopyEquiv.toFun
  have e : P.comp (torusMap k) = (piece k).hom := ContinuousMap.ext (productModel_torusMap k)
  have hb : (piece k) (0, 0) = (0, vertex) := Prod.ext rfl (lobe_zero k)
  have h := eval_comp (torusMap k) P (piece k).hom (torusMap_zero k) origin_model hb e g
  change ((AddCircle.windingNumberIso _).prodCongr roseCoordinates)
    (prodGroup 0 vertex (mapOfEq P origin_model (mapOfEq (torusMap k) _ g))) = _
  rw [h]; apply Prod.ext
  · apply congrArg (AddCircle.windingNumberIso (p := 1) 0)
    change FundamentalGroup.map .fst (0, vertex) (mapOfEq (piece k).hom hb g) = _
    rw [← mapOfEq_rfl, ← mapOfEq_rfl]; exact eval_comp _ _ _ hb rfl rfl rfl g
  · change roseCoordinates (FundamentalGroup.map .snd (0, vertex) (mapOfEq (piece k).hom hb g)) = _
    rw [← mapOfEq_rfl]
    have ec := eval_comp (piece k).hom (.snd : C(UnitAddCircle × Rose,Rose))
      ((lobe k).comp .snd) hb rfl (lobe_zero k) rfl g
    rw [ec, mapOfEq_comp .snd (lobe k) rfl (lobe_zero k) (lobe_zero k), MonoidHom.comp_apply]
    have d := roseCoordinates_lobe k (FundamentalGroup.map (.snd : C(UnitAddCircle × UnitAddCircle,
      UnitAddCircle)) (0, 0) g)
    rw [mapOfEq_rfl]; exact d

/-- **The centre of the glued-torus fundamental group is exactly the longitude direction.**
In the product coordinates, the central subgroup consists of all integer longitude windings
and the identity word in the meridians. In particular no nontrivial word in the two
meridians commutes with every loop.

Source: Derived here for the marked group in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.2, Exercise 8, printed p. 53. -/
theorem center_coordinates :
    (Subgroup.center (FundamentalGroup (pushout seam seam : TopCat) origin)).map coordinates =
      (⊤ : Subgroup (Multiplicative ℤ)).prod (⊥ : Subgroup (FreeGroup Bool)) := by
  rw [Subgroup.map_center_eq coordinates, Subgroup.center_prod, CommGroup.center_eq_top,
    FreeGroup.center_eq_bot_of_nontrivial]

end CommonLongitude
