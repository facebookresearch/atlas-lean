/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Homotopies into degreewise products

The universal property of each evaluation limit cone assembles a family of
component homotopies into a homotopy with values in the product complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Homotopy

variable {C : Type*} [Category* C] [Preadditive C]
  {ι : Type*} {c : ComplexShape ι} {α : Type*}
  (L : α → HomologicalComplex C c) (p : Fan L)

/-- The degreewise cone with the original homotopy components as its legs. -/
def degreewiseProductComponentCone {K : HomologicalComplex C c} {f g : K ⟶ p.pt}
    (h : ∀ a, Homotopy (f ≫ p.proj a) (g ≫ p.proj a)) (i j : ι) :
    Cone (Discrete.functor L ⋙ HomologicalComplex.eval C c j) where
  pt := K.X i
  π := Discrete.natTrans (fun a => (h a.as).hom i j)

/-- A family of homotopies after the product projections lifts to a homotopy
when every evaluation of the fan is a limit cone. -/
noncomputable def ofDegreewiseProduct
    (hp : ∀ j, IsLimit ((HomologicalComplex.eval C c j).mapCone p))
    {K : HomologicalComplex C c} {f g : K ⟶ p.pt}
    (h : ∀ a, Homotopy (f ≫ p.proj a) (g ≫ p.proj a)) : Homotopy f g := by
  let v : ∀ i j, K.X i ⟶ p.pt.X j :=
    fun i j => (hp j).lift (degreewiseProductComponentCone L p h i j)
  have hv (a : α) (i j : ι) :
      v i j ≫ (p.proj a).f j = (h a).hom i j := by
    let q := degreewiseProductComponentCone L p h i j
    let projection : p.pt.X j ⟶ (L a).X j := (p.proj a).f j
    have evaluatedProjection :
        ((HomologicalComplex.eval C c j).mapCone p).π.app (Discrete.mk a) = projection := rfl
    have homotopyLeg : q.π.app (Discrete.mk a) = (h a).hom i j := rfl
    have liftedProjection :
        (hp j).lift q ≫ ((HomologicalComplex.eval C c j).mapCone p).π.app (Discrete.mk a) =
          q.π.app (Discrete.mk a) :=
      (hp j).fac q (Discrete.mk a)
    change (hp j).lift q ≫ projection = (h a).hom i j
    exact (congrArg (fun f => (hp j).lift q ≫ f) evaluatedProjection.symm).trans
      (liftedProjection.trans homotopyLeg)
  refine
    { hom := v
      zero := ?_
      comm := ?_ }
  · intro i j hij
    apply (hp j).hom_ext
    intro a
    change v i j ≫ (p.proj a.as).f j = 0 ≫ (p.proj a.as).f j
    rw [hv a.as i j, (h a.as).zero i j hij, zero_comp]
  · intro i
    apply (hp i).hom_ext
    intro a
    change f.f i ≫ (p.proj a.as).f i =
      (dNext i v + prevD i v + g.f i) ≫ (p.proj a.as).f i
    rw [Preadditive.add_comp, Preadditive.add_comp,
      ← dNext_comp_right v (p.proj a.as) i,
      ← prevD_comp_right v (p.proj a.as) i]
    simp_rw [hv a.as]
    simpa only [HomologicalComplex.comp_f] using (h a.as).comm i

/-- The lifted homotopy has the prescribed component after each projection. -/
@[reassoc (attr := simp)]
lemma ofDegreewiseProduct_hom_comp_proj
    (hp : ∀ j, IsLimit ((HomologicalComplex.eval C c j).mapCone p))
    {K : HomologicalComplex C c} {f g : K ⟶ p.pt}
    (h : ∀ a, Homotopy (f ≫ p.proj a) (g ≫ p.proj a))
    (a : α) (i j : ι) :
    (ofDegreewiseProduct L p hp h).hom i j ≫ (p.proj a).f j = (h a).hom i j := by
  let q := degreewiseProductComponentCone L p h i j
  let projection : p.pt.X j ⟶ (L a).X j := (p.proj a).f j
  have liftedComponent : (ofDegreewiseProduct L p hp h).hom i j = (hp j).lift q := rfl
  have evaluatedProjection :
      ((HomologicalComplex.eval C c j).mapCone p).π.app (Discrete.mk a) = projection := rfl
  have homotopyLeg : q.π.app (Discrete.mk a) = (h a).hom i j := rfl
  have liftedProjection :
      (hp j).lift q ≫ ((HomologicalComplex.eval C c j).mapCone p).π.app (Discrete.mk a) =
        q.π.app (Discrete.mk a) :=
    (hp j).fac q (Discrete.mk a)
  change (ofDegreewiseProduct L p hp h).hom i j ≫ projection = (h a).hom i j
  exact (congrArg (fun m : K.X i ⟶ p.pt.X j => m ≫ projection) liftedComponent).trans
    ((congrArg (fun f => (hp j).lift q ≫ f) evaluatedProjection.symm).trans
      (liftedProjection.trans homotopyLeg))

end Homotopy
