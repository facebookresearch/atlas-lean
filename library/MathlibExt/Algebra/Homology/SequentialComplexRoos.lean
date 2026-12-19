/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitDifference
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The Roos sequence of a tower with degreewise transition sections

Pointwise product formation gives the original complex difference in every
degree. Actual degreewise sections make that difference epic, without requiring
sections of cochain maps. Its original limit inclusion and difference therefore
form a short exact sequence of complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {ι : Type w} {c : ComplexShape ι}

/-- Countable products of complexes are formed in every original degree. -/
def complexCountableProductsForRoos : HasCountableProducts (HomologicalComplex C c) where
  out J := by infer_instance

attribute [local instance] complexCountableProductsForRoos

private theorem eval_sequentialDifference_piComparison
    (T : ℕᵒᵖ ⥤ HomologicalComplex C c) (i : ι) :
    (sequentialDifference T).f i ≫
        piComparison (eval C c i) (fun n : ℕ => T.obj (Opposite.op n)) =
      piComparison (eval C c i) (fun n : ℕ => T.obj (Opposite.op n)) ≫
        sequentialDifference (T ⋙ eval C c i) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, sequentialDifference_π]
  change (eval C c i).map (sequentialDifference T) ≫
      (eval C c i).map (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) =
    piComparison (eval C c i) (fun n : ℕ => T.obj (Opposite.op n)) ≫
      (Pi.π (fun n : ℕ => (T.obj (Opposite.op n)).X i) n -
        Pi.π (fun n : ℕ => (T.obj (Opposite.op n)).X i) (n + 1) ≫
          (T.map (homOfLE (Nat.le_succ n)).op).f i)
  rw [← Functor.map_comp, sequentialDifference_π, Functor.map_sub, Functor.map_comp,
    Preadditive.comp_sub, piComparison_comp_π, piComparison_comp_π_assoc]

/-- The original complex Roos difference is epic when every actual
transition component has a right inverse. -/
theorem epi_sequentialDifference_of_degreewise_sections
    (T : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (s : ∀ (n : ℕ) (i : ι), (T.obj (Opposite.op n)).X i ⟶
      (T.obj (Opposite.op (n + 1))).X i)
    (hs : ∀ (n : ℕ) (i : ι),
      s n i ≫ (T.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _) :
    Epi (sequentialDifference T) := by
  apply epi_of_epi_f
  intro i
  let E := eval C c i
  let e := PreservesProduct.iso E (fun n : ℕ => T.obj (Opposite.op n))
  have he : (sequentialDifference T).f i ≫ e.hom =
      e.hom ≫ sequentialDifference (T ⋙ E) := by
    simpa only [e, PreservesProduct.iso_hom] using eval_sequentialDifference_piComparison T i
  letI : Epi (sequentialDifference (T ⋙ E)) :=
    epi_sequentialDifference_of_sections (T ⋙ E) (fun n => s n i) (fun n => hs n i)
  have hcomp : Epi ((sequentialDifference T).f i ≫ e.hom) := by
    rw [he]
    infer_instance
  exact (epi_comp_iff_of_isIso _ e.hom).mp hcomp

/-- The actual inverse-limit inclusion and Roos difference form a short
exact sequence; the epimorphism is earned from degreewise transition sections. -/
def sequentialComplexRoosShortExact
    (T : ℕᵒᵖ ⥤ HomologicalComplex C c) [HasLimit T]
    (s : ∀ (n : ℕ) (i : ι), (T.obj (Opposite.op n)).X i ⟶
      (T.obj (Opposite.op (n + 1))).X i)
    (hs : ∀ (n : ℕ) (i : ι),
      s n i ≫ (T.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _) :
    (sequentialLimitShortComplex T).ShortExact where
  exact := sequentialLimitShortComplex_exact T
  mono_f := inferInstance
  epi_g := epi_sequentialDifference_of_degreewise_sections T s hs

end HomologicalComplex
