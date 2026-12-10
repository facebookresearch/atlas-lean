/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FirstWeight
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTails
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteExtensions
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.LastColumn

/-!
# Actual diagrams of finite negative columns and their product limits

An existing normalized negative-cyclic coefficient diagram determines
its stage functors, natural bonding maps and actual projection maps.
These organize into the functor of inverse column towers. The proved
strict product-limit comparisons are natural in every original
coefficient arrow. Their output is a cochain-limit isomorphism, earned
from the explicit finite-coordinate universal property.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u v w

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDiagrams

variable {R : Type u} [CommRing R] {J : Type v} [Category.{w} J]
    (F : J ⥤ GradedMixed R) (p : ℤ) (D : NegativeCyclicDiagram F p)

/-- The actual width-k cochain functor retains every original finite coefficient map. -/
def stageFunctor (k : ℕ) : J ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj j := complex (D.toModel j) k
  map {i j} f := ColumnMaps.map (F.map f) (D.toModel i) (D.toModel j)
    (D.complex.map f) (D.map_eq i j f) k
  map_id j := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    refine funext fun (i : Fin k) => ?_
    change ((F.map (𝟙 j)).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ)) (x i) = x i
    rw [F.map_id]
    rfl
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    refine funext fun (i : Fin k) => ?_
    change ((F.map (f ≫ g)).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ)) (x i) =
      ((F.map g).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ))
        (((F.map f).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ)) (x i))
    rw [F.map_comp]
    rfl

/-- Forgetting higher columns is natural in the same original coefficient diagram. -/
def bondingNat {k l : ℕ} (h : k ≤ l) : stageFunctor F p D l ⟶ stageFunctor F p D k where
  app j := bonding (D.toModel j) h
  naturality i j f :=
    ColumnMaps.map_bonding (F.map f) (D.toModel i) (D.toModel j)
      (D.complex.map f) (D.map_eq i j f) h

/-- The original normalized full diagram has the actual natural width-k projection. -/
def projectionNat (k : ℕ) : D.complex ⟶ stageFunctor F p D k where
  app j := projection (D.toModel j) k
  naturality i j f :=
    (ColumnMaps.projection_map (F.map f) (D.toModel i) (D.toModel j)
      (D.complex.map f) (D.map_eq i j f) k).symm

/-- Full diagram projections retain their original composites with every natural column bonding. -/
theorem projectionNat_bonding {k l : ℕ} (h : k ≤ l) :
    projectionNat F p D l ≫ bondingNat F p D h = projectionNat F p D k := by
  apply NatTrans.ext
  funext j
  exact projection_bonding (D.toModel j) h

/-- The original coefficient diagram determines its actual functor of inverse column towers. -/
def towerFunctor : J ⥤ (ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) where
  obj j := ColumnTower.tower (D.toModel j)
  map {i j} f := ColumnTower.map (D.toModel i) (D.toModel j)
    (F.map f) (D.complex.map f) (D.map_eq i j f)
  map_id j := by
    apply NatTrans.ext
    funext k
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    refine funext fun (i : Fin k.unop) => ?_
    change ((F.map (𝟙 j)).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ)) (x i) = x i
    rw [F.map_id] <;> rfl
  map_comp f g := by
    apply NatTrans.ext
    funext k
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    refine funext fun (i : Fin k.unop) => ?_
    change ((F.map (f ≫ g)).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ)) (x i) =
      ((F.map g).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ))
        (((F.map f).map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ)) (x i))
    rw [F.map_comp] <;> rfl

/-- The ordinary limits of the actual finite-column towers form their native cochain functor. -/
def limitFunctor : J ⥤ CochainComplex (ModuleCat.{u} R) ℤ := towerFunctor F p D ⋙ lim

/-- The actual full coefficient diagram is naturally isomorphic to its ordinary finite-column limit. -/
def productLimitNatIso : D.complex ≅ limitFunctor F p D :=
  let app (j : J) : D.complex.obj j ≅ (limitFunctor F p D).obj j :=
    ColumnLimit.productLimitIso (D.toModel j)
  NatIso.ofComponents (F := D.complex) (G := limitFunctor F p D) app (by
    intro i j f
    change D.complex.map f ≫ (ColumnLimit.productLimitIso (D.toModel j)).hom =
      (ColumnLimit.productLimitIso (D.toModel i)).hom ≫
        ColumnLimit.coefficientLimitMap (D.toModel i) (D.toModel j)
          (F.map f) (D.complex.map f) (D.map_eq i j f)
    exact (ColumnLimit.productLimitIso_naturality (D.toModel i) (D.toModel j)
      (F.map f) (D.complex.map f) (D.map_eq i j f)).symm)

/-- The natural strict comparison has the original projection in every coefficient object and width. -/
@[reassoc]
theorem productLimitNatIso_hom_π (j : J) (k : ℕᵒᵖ) :
    (productLimitNatIso F p D).hom.app j ≫ limit.π (ColumnTower.tower (D.toModel j)) k =
      (projectionNat F p D k.unop).app j := by
  change (ColumnLimit.productLimitIso (D.toModel j)).hom ≫
    limit.π (ColumnTower.tower (D.toModel j)) k = projection (D.toModel j) k.unop
  exact ColumnLimit.productLimitIso_hom_π (D.toModel j) k

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDiagrams
