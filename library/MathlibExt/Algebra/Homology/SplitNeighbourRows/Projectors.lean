/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Data

/-!
# The original split-neighbour projection and section

The model is the existing zero-differential functor applied to the structural homology
objects. Both chain maps are constructed from the supplied native sections and retractions.
No homology objects, abelian structure or biproduct existence is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  (R : NeighbourSplitRows K)

/-- The cycles retraction followed by the supplied homology projection is a chain map. -/
def projection : K ⟶ (zeroDifferentialFunctor c).obj R.H where
  f i := (R.termSplitting i).r ≫ R.p i
  comm' := by
    intro i j h
    change ((R.termSplitting i).r ≫ R.p i) ≫ 0 =
      K.d i j ≫ ((R.termSplitting j).r ≫ R.p j)
    rw [comp_zero, R.differential i j h]
    simp only [Category.assoc, (R.termSplitting j).f_r_assoc, R.bp, comp_zero]

/-- The supplied homology section followed by the cycles inclusion is a chain map. -/
def «section» : (zeroDifferentialFunctor c).obj R.H ⟶ K where
  f i := (R.boundarySplitting i).s ≫ R.z i
  comm' := by
    intro i j h
    change ((R.boundarySplitting i).s ≫ R.z i) ≫ K.d i j =
      0 ≫ ((R.boundarySplitting j).s ≫ R.z j)
    rw [zero_comp, R.differential i j h]
    simp only [Category.assoc]
    rw [← Category.assoc (R.z i) (R.q i)
      ((R.edgeIso i j h).hom ≫ R.b j ≫ R.z j), R.zq, zero_comp, comp_zero]

/-- The projection retains its original degreewise formula. -/
@[simp] lemma projection_f (i : ι) :
    R.projection.f i = (R.termSplitting i).r ≫ R.p i := rfl

/-- The section retains its original degreewise formula. -/
@[simp] lemma section_f (i : ι) :
    R.section.f i = (R.boundarySplitting i).s ≫ R.z i := rfl

/-- The model section followed by its projection is the identity of the graded model. -/
lemma section_projection :
    R.section ≫ R.projection = 𝟙 ((zeroDifferentialFunctor c).obj R.H) := by
  apply HomologicalComplex.hom_ext
  intro i
  change ((R.boundarySplitting i).s ≫ R.z i) ≫
    ((R.termSplitting i).r ≫ R.p i) = 𝟙 (R.H i)
  simp only [Category.assoc, (R.termSplitting i).f_r_assoc,
    (R.boundarySplitting i).s_g]

/-- The composite on the original complex is its structural homology projector. -/
lemma projection_section_f (i : ι) :
    (R.projection ≫ R.section).f i = R.homologyProjector i := by
  change ((R.termSplitting i).r ≫ R.p i) ≫
    ((R.boundarySplitting i).s ≫ R.z i) = _
  simp only [homologyProjector, Category.assoc]

/-- The structural homology projector is idempotent. -/
lemma homologyProjector_idempotent (i : ι) :
    R.homologyProjector i ≫ R.homologyProjector i = R.homologyProjector i := by
  rw [← R.projection_section_f i]
  have h : (R.projection ≫ R.section) ≫ (R.projection ≫ R.section) =
      R.projection ≫ R.section := by
    rw [Category.assoc, ← Category.assoc R.section R.projection,
      R.section_projection, Category.id_comp]
  exact congrArg (fun f => f.f i) h

/-- The projection vanishes on the incoming boundary projector. -/
lemma incomingProjector_projection (i : ι) :
    R.incomingProjector i ≫ R.projection.f i = 0 := by
  have hz : R.z i ≫ (R.termSplitting i).r = 𝟙 (R.Z i) :=
    (R.termSplitting i).f_r
  change ((R.termSplitting i).r ≫ (R.boundarySplitting i).r ≫ R.b i ≫ R.z i) ≫
      ((R.termSplitting i).r ≫ R.p i) = 0
  calc
    ((R.termSplitting i).r ≫ (R.boundarySplitting i).r ≫ R.b i ≫ R.z i) ≫
        ((R.termSplitting i).r ≫ R.p i) =
      ((R.termSplitting i).r ≫ (R.boundarySplitting i).r) ≫
        ((R.b i ≫ (R.z i ≫ (R.termSplitting i).r)) ≫ R.p i) := by
      simp only [Category.assoc]
    _ = ((R.termSplitting i).r ≫ (R.boundarySplitting i).r) ≫ (R.b i ≫ R.p i) := by
      rw [hz, Category.comp_id]
    _ = 0 := by rw [R.bp i, comp_zero]

/-- The projection vanishes on the outgoing boundary projector. -/
lemma outgoingProjector_projection (i : ι) :
    R.outgoingProjector i ≫ R.projection.f i = 0 := by
  have hsr : (R.termSplitting i).s ≫ (R.termSplitting i).r = 0 :=
    (R.termSplitting i).s_r
  change (R.q i ≫ (R.termSplitting i).s) ≫
      ((R.termSplitting i).r ≫ R.p i) = 0
  calc
    (R.q i ≫ (R.termSplitting i).s) ≫ ((R.termSplitting i).r ≫ R.p i) =
      R.q i ≫ (((R.termSplitting i).s ≫ (R.termSplitting i).r) ≫ R.p i) := by
      simp only [Category.assoc]
    _ = 0 := by rw [hsr, zero_comp, comp_zero]

/-- The section is fixed by the structural homology projector. -/
lemma section_homologyProjector (i : ι) :
    R.section.f i ≫ R.homologyProjector i = R.section.f i := by
  have hz : R.z i ≫ (R.termSplitting i).r = 𝟙 (R.Z i) :=
    (R.termSplitting i).f_r
  have hp : (R.boundarySplitting i).s ≫ R.p i = 𝟙 (R.H i) :=
    (R.boundarySplitting i).s_g
  change ((R.boundarySplitting i).s ≫ R.z i) ≫
      ((R.termSplitting i).r ≫ R.p i ≫ (R.boundarySplitting i).s ≫ R.z i) =
    (R.boundarySplitting i).s ≫ R.z i
  calc
    ((R.boundarySplitting i).s ≫ R.z i) ≫
        ((R.termSplitting i).r ≫ R.p i ≫ (R.boundarySplitting i).s ≫ R.z i) =
      (((R.boundarySplitting i).s ≫ (R.z i ≫ (R.termSplitting i).r)) ≫ R.p i) ≫
        ((R.boundarySplitting i).s ≫ R.z i) := by
      simp only [Category.assoc]
    _ = ((R.boundarySplitting i).s ≫ R.p i) ≫ ((R.boundarySplitting i).s ≫ R.z i) := by
      rw [hz, Category.comp_id]
    _ = (R.boundarySplitting i).s ≫ R.z i := by rw [hp, Category.id_comp]

/-- The projection is fixed by the structural homology projector. -/
lemma homologyProjector_projection (i : ι) :
    R.homologyProjector i ≫ R.projection.f i = R.projection.f i := by
  have hz : R.z i ≫ (R.termSplitting i).r = 𝟙 (R.Z i) :=
    (R.termSplitting i).f_r
  have hp : (R.boundarySplitting i).s ≫ R.p i = 𝟙 (R.H i) :=
    (R.boundarySplitting i).s_g
  change ((R.termSplitting i).r ≫ R.p i ≫ (R.boundarySplitting i).s ≫ R.z i) ≫
      ((R.termSplitting i).r ≫ R.p i) = (R.termSplitting i).r ≫ R.p i
  calc
    ((R.termSplitting i).r ≫ R.p i ≫ (R.boundarySplitting i).s ≫ R.z i) ≫
        ((R.termSplitting i).r ≫ R.p i) =
      ((R.termSplitting i).r ≫ R.p i) ≫
        (((R.boundarySplitting i).s ≫ (R.z i ≫ (R.termSplitting i).r)) ≫ R.p i) := by
      simp only [Category.assoc]
    _ = ((R.termSplitting i).r ≫ R.p i) ≫ ((R.boundarySplitting i).s ≫ R.p i) := by
      rw [hz, Category.comp_id]
    _ = (R.termSplitting i).r ≫ R.p i := by rw [hp, Category.comp_id]

end HomologicalComplex.NeighbourSplitRows
