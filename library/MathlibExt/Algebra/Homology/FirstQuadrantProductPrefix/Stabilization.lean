/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Graded
public import MathlibExt.Algebra.Homology.FirstQuadrantFiltration

/-!
# Degreewise stabilization of product prefixes and their actual tails

A first-quadrant diagonal in total degree `n` has no first coordinate
above `n`. The native partial-total chart therefore proves that every
prefix cut through degree `n` has already retained that degree of the
original product total. The actual kernel tail vanishes in those degrees;
the signed associated-graded column has its genuine lower support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The native retained-diagonal chart is the actual stable product-prefix isomorphism. -/
def termProjectionIso (p n : ℕ) (h : n ≤ p) :
    ((K.total (ComplexShape.down ℕ)).unop).X n ≅ (stage K p).X n :=
  (partialTotalXIsoOfLE K p n h).unop

/-- The stable term chart is the actual original prefix projection. -/
@[simp]
theorem termProjectionIso_hom (p n : ℕ) (h : n ≤ p) :
    (termProjectionIso K p n h).hom = (projection K p).f n := rfl

/-- Retaining the entire diagonal earns invertibility of the original projection. -/
theorem projection_f_isIso (p n : ℕ) (h : n ≤ p) : IsIso ((projection K p).f n) := by
  rw [← termProjectionIso_hom K p n h]
  infer_instance

/-- The stable original prefix projection has the native inverse. -/
@[reassoc (attr := simp)]
theorem projection_f_inverse (p n : ℕ) (h : n ≤ p) :
    (projection K p).f n ≫ (termProjectionIso K p n h).inv = 𝟙 _ := by
  rw [← termProjectionIso_hom]
  exact (termProjectionIso K p n h).hom_inv_id

/-- The native inverse recovers the original retained diagonal. -/
@[reassoc (attr := simp)]
theorem inverse_projection_f (p n : ℕ) (h : n ≤ p) :
    (termProjectionIso K p n h).inv ≫ (projection K p).f n = 𝟙 _ := by
  rw [← termProjectionIso_hom]
  exact (termProjectionIso K p n h).inv_hom_id

/-- A stable prefix transition is the original full-diagonal comparison between two cuts. -/
theorem transition_f_eq_stable_chart {p q n : ℕ} (h : p ≤ q) (hn : n ≤ p) :
    (transition K h).f n = (termProjectionIso K q n (hn.trans h)).inv ≫
      (termProjectionIso K p n hn).hom := by
  letI := projection_f_isIso K q n (hn.trans h)
  apply (cancel_epi ((projection K q).f n)).1
  have hc := congrArg (fun f => f.f n) (projection_transition K h)
  simpa only [HomologicalComplex.comp_f, Category.assoc,
    termProjectionIso_hom, projection_f_inverse, projection_f_inverse_assoc,
    Category.id_comp] using hc

/-- Once the smaller cut contains the diagonal, the transition is an isomorphism in that degree. -/
theorem transition_f_isIso {p q n : ℕ} (h : p ≤ q) (hn : n ≤ p) :
    IsIso ((transition K h).f n) := by
  rw [transition_f_eq_stable_chart K h hn]
  infer_instance

/-- The native tail inclusion is monic in each cochain degree. -/
instance tailι_f_mono (p n : ℕ) : Mono ((tailι K p).f n) := by
  change Mono ((HomologicalComplex.eval C (ComplexShape.up ℕ) n).map (tailι K p))
  infer_instance

/-- The actual kernel tail has zero inclusion in every fully retained degree. -/
theorem tailι_f_eq_zero_of_le (p n : ℕ) (h : n ≤ p) : (tailι K p).f n = 0 := by
  letI := projection_f_isIso K p n h
  apply (cancel_mono ((projection K p).f n)).1
  have hc := congrArg (fun f => f.f n) (tailι_projection K p)
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, Limits.zero_comp] using hc

/-- The actual tail object vanishes in every degree retained by its prefix cut. -/
theorem tail_X_isZero_of_le (p n : ℕ) (h : n ≤ p) : IsZero ((tail K p).X n) := by
  apply IsZero.of_id_eq_zero
  apply (cancel_mono ((tailι K p).f n)).1
  simp only [tailι_f_eq_zero_of_le K p n h, Category.id_comp, Limits.zero_comp]

/-- The signed original column vanishes below its first-coordinate degree. -/
theorem column_X_isZero_of_lt (p n : ℕ) (h : n < p) : IsZero ((column K p).X n) :=
  (K.totalRow_isZero_X p n h).unop

/-- The actual graded quotient has the lower support of its earned signed column. -/
theorem graded_X_isZero_of_le (p n : ℕ) (h : n ≤ p) : IsZero ((graded K p).X n) := by
  exact IsZero.of_iso (column_X_isZero_of_lt K (p + 1) n (by omega))
    ((HomologicalComplex.eval C (ComplexShape.up ℕ) n).mapIso (gradedColumnIso K p))

variable {K}
  {L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The actual prefix map computes the full total map in every stable degree. -/
@[reassoc]
theorem map_stable_chart (φ : K ⟶ L) (p n : ℕ) (h : n ≤ p) :
    (termProjectionIso L p n h).hom ≫ (map φ p).f n =
      (totalMap φ).f n ≫ (termProjectionIso K p n h).hom := by
  have hc := congrArg (fun f => f.f n) (projection_naturality φ p)
  simpa only [HomologicalComplex.comp_f, termProjectionIso_hom] using hc.symm

/-- The inverse stable charts compute the original full-total map from an actual prefix map. -/
@[reassoc]
theorem inverse_stable_chart_map (φ : K ⟶ L) (p n : ℕ) (h : n ≤ p) :
    (map φ p).f n ≫ (termProjectionIso K p n h).inv =
      (termProjectionIso L p n h).inv ≫ (totalMap φ).f n := by
  apply (cancel_epi (termProjectionIso L p n h).hom).1
  rw [← Category.assoc, map_stable_chart, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end HomologicalComplex₂.FirstQuadrantProductPrefix
