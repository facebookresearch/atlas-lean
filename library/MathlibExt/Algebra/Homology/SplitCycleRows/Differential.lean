/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Projectors

/-!
# Differential readers of the three split-cycle projectors

The incoming and outgoing projectors are individual graded summands.
The differential kills the incoming summand at its source and lands in
that summand at its target. The outgoing summand has the complementary
two readers. This explains why their sum, rather than either term alone,
is the contractible chain endomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- The original differential kills the incoming boundary summand at its source. -/
lemma boundaryProjector_d (i j : ι) : R.boundaryProjector i ≫ K.d i j = 0 := by
  by_cases h : c.Rel i j
  · have hj := (R.rel_iff i j).mp h
    subst j
    rw [R.differential_eq]
    simp only [boundaryProjector, Category.assoc, R.zd, zero_comp, comp_zero]
  · rw [K.shape i j h, comp_zero]

/-- The original differential lands in the incoming boundary summand at its target. -/
lemma d_boundaryProjector (i j : ι) : K.d i j ≫ R.boundaryProjector j = K.d i j := by
  by_cases h : c.Rel i j
  · have hj := (R.rel_iff i j).mp h
    subst j
    rw [R.differential_eq]
    simp only [boundaryProjector, Category.assoc,
      (R.splitting₂ (e i)).f_r_assoc, (R.splitting₁ (e i)).f_r_assoc]
  · rw [K.shape i j h, zero_comp]

/-- The differential of the outgoing summand is the full original differential. -/
lemma outgoingProjector_d (i j : ι) : R.outgoingProjector i ≫ K.d i j = K.d i j := by
  by_cases h : c.Rel i j
  · have hj := (R.rel_iff i j).mp h
    subst j
    rw [R.differential_eq]
    simp only [outgoingProjector, Category.assoc, (R.splitting₂ i).s_g_assoc]
  · rw [K.shape i j h, comp_zero]

/-- The original differential has zero outgoing component at its target. -/
lemma d_outgoingProjector (i j : ι) : K.d i j ≫ R.outgoingProjector j = 0 := by
  by_cases h : c.Rel i j
  · have hj := (R.rel_iff i j).mp h
    subst j
    rw [R.differential_eq]
    simp only [outgoingProjector, Category.assoc, R.zd, zero_comp, comp_zero]
  · rw [K.shape i j h, zero_comp]

/-- The chosen homology representatives have zero original differential. -/
lemma homologyProjector_d (i j : ι) : R.homologyProjector i ≫ K.d i j = 0 := by
  by_cases h : c.Rel i j
  · have hj := (R.rel_iff i j).mp h
    subst j
    rw [R.differential_eq]
    simp only [homologyProjector, Category.assoc, R.zd, zero_comp, comp_zero]
  · rw [K.shape i j h, comp_zero]

/-- The original differential has zero chosen homology component at its target. -/
lemma d_homologyProjector (i j : ι) : K.d i j ≫ R.homologyProjector j = 0 := by
  by_cases h : c.Rel i j
  · have hj := (R.rel_iff i j).mp h
    subst j
    rw [R.differential_eq]
    simp only [homologyProjector, Category.assoc,
      (R.splitting₂ (e i)).f_r_assoc, R.bp, zero_comp, comp_zero]
  · rw [K.shape i j h, zero_comp]

end HomologicalComplex.SplitCycleRows
