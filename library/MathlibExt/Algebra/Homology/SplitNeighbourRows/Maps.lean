/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Homotopy

/-!
# Maps between endpoint-aware split-neighbour models

The section of the source and projection of the target assign a map to every original
chain map. Composition is proved through the native homotopy on the middle complex.
Homotopies between zero-differential models are actual equalities.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}

/-- A native homotopy between zero-differential models is equality of the original maps. -/
lemma eq_of_model_homotopy {A B : ι → C}
    {f g : (zeroDifferentialFunctor c).obj A ⟶ (zeroDifferentialFunctor c).obj B}
    (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  have hA := zeroDifferentialFunctor_obj_d (c := c) A i (c.next i)
  have hB := zeroDifferentialFunctor_obj_d (c := c) B (c.prev i) i
  simpa only [dNext, prevD, AddMonoidHom.mk'_apply, hA, hB, zero_comp, comp_zero,
    zero_add] using h.comm i

variable {K L M : HomologicalComplex C c}
  (R : NeighbourSplitRows K) (S : NeighbourSplitRows L) (T : NeighbourSplitRows M)

/-- Original chain maps induce actual maps between the supplied split-neighbour models. -/
def modelMap (f : K ⟶ L) :
    (zeroDifferentialFunctor c).obj R.H ⟶ (zeroDifferentialFunctor c).obj S.H :=
  R.section ≫ f ≫ S.projection

/-- The induced map retains the original section, chain map and projection component. -/
lemma modelMap_f (f : K ⟶ L) (i : ι) :
    (R.modelMap S f).f i =
      (R.boundarySplitting i).s ≫ R.z i ≫ f.f i ≫
        (S.termSplitting i).r ≫ S.p i := by
  change ((R.boundarySplitting i).s ≫ R.z i) ≫
    (f.f i ≫ (S.termSplitting i).r ≫ S.p i) = _
  exact Category.assoc (R.boundarySplitting i).s (R.z i)
    (f.f i ≫ (S.termSplitting i).r ≫ S.p i)

/-- The induced map of an original identity is the model identity. -/
lemma modelMap_id :
    R.modelMap R (𝟙 K) = 𝟙 ((zeroDifferentialFunctor c).obj R.H) := by
  rw [modelMap, Category.id_comp, R.section_projection]

/-- Original chain homotopies remain native homotopies after model section/projection. -/
def modelMapHomotopy {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (R.modelMap S f) (R.modelMap S g) := by
  simpa only [modelMap, Category.assoc] using
    (h.compRight S.projection).compLeft R.section

/-- Original homotopic maps have equal split-neighbour model maps. -/
lemma modelMap_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) :
    R.modelMap S f = R.modelMap S g :=
  eq_of_model_homotopy (R.modelMapHomotopy S h)

/-- The middle-complex homotopy proves functorial composition of model maps. -/
lemma modelMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    R.modelMap T (f ≫ g) = R.modelMap S f ≫ S.modelMap T g := by
  apply eq_of_model_homotopy
  simpa only [modelMap, Category.assoc, Category.id_comp, Category.comp_id] using
    (S.homotopyIdProjector.compRight (g ≫ T.projection)).compLeft (R.section ≫ f)

/-- The zero original chain map has zero model map. -/
lemma modelMap_zero : R.modelMap S (0 : K ⟶ L) = 0 := by
  simp only [modelMap, zero_comp, comp_zero]

/-- Model maps preserve addition of original chain maps. -/
lemma modelMap_add (f g : K ⟶ L) :
    R.modelMap S (f + g) = R.modelMap S f + R.modelMap S g := by
  simp only [modelMap, Preadditive.comp_add, Preadditive.add_comp]

/-- Model maps preserve the additive inverse of an original chain map. -/
lemma modelMap_neg (f : K ⟶ L) : R.modelMap S (-f) = -R.modelMap S f := by
  simp only [modelMap, Preadditive.comp_neg, Preadditive.neg_comp]

/-- The model assignment is an additive map on the original Hom group. -/
def modelMapAddHom :
    (K ⟶ L) →+ ((zeroDifferentialFunctor c).obj R.H ⟶ (zeroDifferentialFunctor c).obj S.H) where
  toFun := R.modelMap S
  map_zero' := R.modelMap_zero S
  map_add' := R.modelMap_add S

/-- A native original homotopy equivalence gives an actual model isomorphism. -/
def modelIso (e : HomotopyEquiv K L) :
    (zeroDifferentialFunctor c).obj R.H ≅ (zeroDifferentialFunctor c).obj S.H where
  hom := R.modelMap S e.hom
  inv := S.modelMap R e.inv
  hom_inv_id := by
    calc
      R.modelMap S e.hom ≫ S.modelMap R e.inv =
          R.modelMap R (e.hom ≫ e.inv) := (R.modelMap_comp S R _ _).symm
      _ = R.modelMap R (𝟙 K) := R.modelMap_eq_of_homotopy R e.homotopyHomInvId
      _ = 𝟙 _ := R.modelMap_id
  inv_hom_id := by
    calc
      S.modelMap R e.inv ≫ R.modelMap S e.hom =
          S.modelMap S (e.inv ≫ e.hom) := (S.modelMap_comp R S _ _).symm
      _ = S.modelMap S (𝟙 L) := S.modelMap_eq_of_homotopy S e.homotopyInvHomId
      _ = 𝟙 _ := S.modelMap_id

/-- The degree object isomorphism is the native component of the earned model isomorphism. -/
def modelDegreeIso (e : HomotopyEquiv K L) (i : ι) : R.H i ≅ S.H i :=
  (HomologicalComplex.eval C c i).mapIso (R.modelIso S e)

/-- Original maps followed by target projection are homotopic to the model readout
preceded by source projection. -/
def projectionModelMapHomotopy (f : K ⟶ L) :
    Homotopy (f ≫ S.projection) (R.projection ≫ R.modelMap S f) := by
  simpa only [modelMap, Category.assoc, Category.id_comp] using
    R.homotopyIdProjector.compRight (f ≫ S.projection)

/-- Original maps preceded by source section are homotopic to model readout followed
by target section. -/
def sectionModelMapHomotopy (f : K ⟶ L) :
    Homotopy (R.section ≫ f) (R.modelMap S f ≫ S.section) := by
  simpa only [modelMap, Category.assoc, Category.comp_id] using
    S.homotopyIdProjector.compLeft (R.section ≫ f)

end HomologicalComplex.NeighbourSplitRows
