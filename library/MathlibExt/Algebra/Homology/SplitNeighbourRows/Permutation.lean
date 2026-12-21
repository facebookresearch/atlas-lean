/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Coefficients
public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel

/-!
# The complete-neighbour public model as an endpoint-aware datum

A permutation-shaped public split-cycle row has an edge at every source and target.
It therefore supplies the endpoint-aware record by actual equality transports. The
original public projection and section are retained without rewriting the old layer.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- Actual public permutation rows give endpoint-aware data, with no new model assumption. -/
def ofPermutation : NeighbourSplitRows K where
  B := R.B
  Z := R.Z
  H := R.H
  D i := R.B (e i)
  b := R.b
  p := R.p
  z := R.z
  q := R.d
  bp := R.bp
  zq := R.zd
  boundarySplitting := R.splitting₁
  termSplitting := R.splitting₂
  edgeIso i j h := eqToIso (congrArg R.B ((R.rel_iff i j).mp h))
  differential i j h := by
    obtain rfl := (R.rel_iff i j).mp h
    simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using R.differential_eq i
  incomingZero i h := by
    have hr : c.Rel (e.symm i) i := (R.rel_iff (e.symm i) i).mpr (e.apply_symm_apply i)
    have hp := c.prev_eq' hr
    exact False.elim (h (by simpa only [hp] using hr))
  outgoingZero i h := by
    have hr : c.Rel i (e i) := (R.rel_iff i (e i)).mpr rfl
    have hn := c.next_eq' hr
    exact False.elim (h (by simpa only [hn] using hr))

/-- The endpoint-aware projection is exactly the existing public homology projection. -/
lemma ofPermutation_projection : R.ofPermutation.projection = R.homologyProjection := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

/-- The endpoint-aware section is exactly the existing public homology section. -/
lemma ofPermutation_section : R.ofPermutation.section = R.homologySection := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

/-- The graded homology family remains the original family of the public data. -/
lemma ofPermutation_H (i : ι) : R.ofPermutation.H i = R.H i := rfl

/-- The inverse edge identification is the original equality transport. -/
lemma ofPermutation_edge_inv (i j : ι) (h : c.Rel i j) :
    (R.ofPermutation.edgeIso i j h).inv =
      eqToHom (congrArg R.B ((R.rel_iff i j).mp h).symm) := rfl

/-- The endpoint-aware homotopy component retains the existing public component. -/
lemma ofPermutation_component (i j : ι) :
    R.ofPermutation.component i j = R.rowHomComponent i j := by
  classical
  by_cases h : c.Rel j i
  · simp only [component, SplitCycleRows.rowHomComponent, ofPermutation, dif_pos h,
      eqToIso_inv]
  · simp only [component, SplitCycleRows.rowHomComponent, dif_neg h]

/-- The public composite projector is preserved through the endpoint-aware adapter. -/
lemma ofPermutation_projector :
    R.ofPermutation.projection ≫ R.ofPermutation.section =
      R.homologyProjection ≫ R.homologySection := by
  rw [R.ofPermutation_projection, R.ofPermutation_section]

end HomologicalComplex.NeighbourSplitRows
