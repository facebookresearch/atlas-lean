/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Maps
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Chosen homology readout of the elementary split-neighbour model

Homology hypotheses are local to this layer. The core native homotopy equivalence
does not use them. The existing zero-differential homology owner normalizes the
model chart; no second homology factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (R : NeighbourSplitRows K) (S : NeighbourSplitRows L)
  [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
  [∀ i, ((zeroDifferentialFunctor c).obj R.H).HasHomology i]
  [∀ i, ((zeroDifferentialFunctor c).obj S.H).HasHomology i]

/-- The explicit elementary homotopy equivalence makes the actual projection a quasi-isomorphism. -/
lemma quasiIso_projection : QuasiIso R.projection :=
  R.homotopyEquiv.quasiIso_hom

/-- The explicit elementary inverse makes the actual section a quasi-isomorphism. -/
lemma quasiIso_section : QuasiIso R.section :=
  R.homotopyEquiv.quasiIso_inv

/-- The actual homology is the structural graded object through the existing native model chart. -/
def homologyIso (i : ι) : K.homology i ≅ R.H i :=
  R.homotopyEquiv.toHomologyIso i ≪≫
    zeroDifferentialHomologyIso ((zeroDifferentialFunctor c).obj R.H) i (fun _ _ => rfl)

/-- The forward homology chart retains its actual projection and zero-model normalization. -/
lemma homologyIso_hom (i : ι) :
    (R.homologyIso i).hom = homologyMap R.projection i ≫
      (zeroDifferentialHomologyIso ((zeroDifferentialFunctor c).obj R.H)
        i (fun _ _ => rfl)).hom := rfl

/-- The inverse homology chart retains the original section and native inverse normalization. -/
lemma homologyIso_inv (i : ι) :
    (R.homologyIso i).inv =
      (zeroDifferentialHomologyIso ((zeroDifferentialFunctor c).obj R.H)
        i (fun _ _ => rfl)).inv ≫ homologyMap R.section i := rfl

/-- Projection compatibility up to the native homotopy gives the homology-map square. -/
lemma homologyProjection_modelMap (f : K ⟶ L) (i : ι) :
    homologyMap f i ≫ homologyMap S.projection i =
      homologyMap R.projection i ≫ homologyMap (R.modelMap S f) i := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact (R.projectionModelMapHomotopy S f).homologyMap_eq i

/-- The homology readout is natural in every original chain map, with no preservation assumption. -/
lemma homologyIso_naturality (f : K ⟶ L) (i : ι) :
    homologyMap f i ≫ (S.homologyIso i).hom =
      (R.homologyIso i).hom ≫ (R.modelMap S f).f i := by
  rw [homologyIso_hom, homologyIso_hom, ← Category.assoc,
    R.homologyProjection_modelMap S f i, Category.assoc]
  rw [zeroDifferentialHomologyIso_naturality (R.modelMap S f) i
    (fun _ _ => rfl) (fun _ _ => rfl)]
  rw [Category.assoc]

/-- A nonzero structural homology object gives nonzero actual homology through the earned chart. -/
lemma not_isZero_homology_of_structural (i : ι) (h : ¬ IsZero (R.H i)) :
    ¬ IsZero (K.homology i) := by
  intro hz
  exact h (hz.of_iso (R.homologyIso i).symm)

/-- Structural zero homology and actual zero homology are equivalent through the native chart. -/
lemma isZero_homology_iff (i : ι) :
    IsZero (K.homology i) ↔ IsZero (R.H i) :=
  Iso.isZero_iff (R.homologyIso i)

/-- The model readout of a native original homotopy equivalence is the earned homology iso map. -/
lemma homologyIso_modelDegree (e : HomotopyEquiv K L) (i : ι) :
    homologyMap e.hom i ≫ (S.homologyIso i).hom =
      (R.homologyIso i).hom ≫ (R.modelDegreeIso S e i).hom := by
  simpa only [modelDegreeIso, modelIso, Functor.mapIso_hom] using
    R.homologyIso_naturality S e.hom i

end HomologicalComplex.NeighbourSplitRows
