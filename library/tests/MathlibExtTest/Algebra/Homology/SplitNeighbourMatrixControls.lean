/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.FiniteInterval
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.Tactic

/-!
# Finite split-neighbour models in a nonabelian matrix category

The native matrix completion has finite biproducts and is preadditive. Multiplication
by two on its rank-one object is monic and epic but has no inverse. Thus the elementary
finite-interval model is instantiated without an abelian category assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace SplitNeighbourMatrixControls

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.NeighbourSplitRows

/-- The native finite matrix completion of the opposite integer one-object category. -/
abbrev C := Mat_ (SingleObj ℤᵐᵒᵖ)

/-- The original rank-one object, using the native embedding. -/
def unit : C :=
  (Mat_.embedding (SingleObj ℤᵐᵒᵖ)).obj (SingleObj.star ℤᵐᵒᵖ)

/-- Integer scalar endomorphisms retain their original matrix entry. -/
def scalar (n : ℤ) : unit ⟶ unit :=
  (Mat_.embedding (SingleObj ℤᵐᵒᵖ)).map (MulOpposite.op n)

/-- The original scalar entry is n. -/
lemma scalar_entry (n : ℤ) :
    MulOpposite.unop (scalar n PUnit.unit PUnit.unit) = n := rfl

/-- Zero scalar gives the zero matrix morphism. -/
lemma scalar_zero : scalar 0 = 0 := by
  apply Mat_.hom_ext
  intro i j
  rfl

/-- The unit scalar is the native matrix identity. -/
lemma scalar_one : scalar 1 = 𝟙 unit :=
  (Mat_.embedding (SingleObj ℤᵐᵒᵖ)).map_id _

/-- Scalar addition is original matrix addition. -/
lemma scalar_add (m n : ℤ) : scalar (m + n) = scalar m + scalar n := by
  apply Mat_.hom_ext
  intro i j
  rfl

/-- The composition of scalar matrices has the original integer order. -/
lemma scalar_comp (m n : ℤ) : scalar m ≫ scalar n = scalar (m * n) := by
  rw [scalar, scalar, ← Functor.map_comp]
  rfl

/-- A nonzero scalar is a genuinely nonzero matrix morphism. -/
lemma scalar_ne_zero (n : ℤ) (h : n ≠ 0) : scalar n ≠ 0 := by
  intro hn
  have hx := congrArg (fun f : unit ⟶ unit =>
    MulOpposite.unop (f PUnit.unit PUnit.unit)) hn
  exact h hx

/-- Right composition with two is injective on each original matrix entry. -/
instance scalar_two_mono : Mono (scalar 2) where
  right_cancellation {X} f g h := by
    apply Mat_.hom_ext
    intro i j
    apply MulOpposite.unop_injective
    have hx := congrArg (fun a => MulOpposite.unop (a i j)) h
    have hv : MulOpposite.unop (f i j) * 2 = MulOpposite.unop (g i j) * 2 := by
      simpa [scalar, unit, Mat_.comp_apply, SingleObj.comp_as_mul] using hx
    omega

/-- Left composition with two is injective on each original matrix entry. -/
instance scalar_two_epi : Epi (scalar 2) where
  left_cancellation {X} f g h := by
    apply Mat_.hom_ext
    intro i j
    apply MulOpposite.unop_injective
    have hx := congrArg (fun a => MulOpposite.unop (a i j)) h
    have hv : 2 * MulOpposite.unop (f i j) = 2 * MulOpposite.unop (g i j) := by
      simpa [scalar, unit, Mat_.comp_apply, SingleObj.comp_as_mul] using hx
    omega

/-- A matrix inverse of two would be an integer solution of 2a=1. -/
lemma scalar_two_not_isIso : ¬ IsIso (scalar 2) := by
  intro h
  letI := h
  have hh := IsIso.hom_inv_id (scalar 2)
  have hx := congrArg (fun a => MulOpposite.unop (a PUnit.unit PUnit.unit)) hh
  have hv : 2 * MulOpposite.unop (inv (scalar 2) PUnit.unit PUnit.unit) = 1 := by
    simpa [scalar, unit, Mat_.comp_apply, SingleObj.comp_as_mul,
      Mat_.id_apply] using hx
  omega

/-- The actual matrix category is not balanced, despite its finite biproducts. -/
lemma not_balanced : ¬ Nonempty (Balanced C) := by
  rintro ⟨h⟩
  letI := h
  have hi : IsIso (scalar 2) := isIso_of_mono_of_epi (scalar 2)
  exact scalar_two_not_isIso hi

/-- The actual category cannot be abelian, since abelian categories are balanced. -/
lemma not_abelian : ¬ Nonempty (Abelian C) := by
  rintro ⟨h⟩
  letI := h
  exact not_balanced ⟨inferInstance⟩

/-- The three-index finite-interval complex is an actual object of the nonabelian category. -/
def interval : HomologicalComplex C FiniteInterval.shape :=
  FiniteInterval.complex unit unit

/-- Its actual native row splittings contain no abelian hypothesis. -/
def intervalRows : NeighbourSplitRows interval :=
  FiniteInterval.rows unit unit

/-- The middle homology model is the originally chosen rank-one object. -/
lemma interval_model_middle : intervalRows.H 1 = unit := rfl

/-- Both finite endpoint model objects are zero. -/
lemma interval_model_endpoints :
    IsZero (intervalRows.H 0) ∧ IsZero (intervalRows.H 2) :=
  FiniteInterval.endpoint_homology_zero unit unit

/-- The elementary finite complex has its native homotopy equivalence. -/
def intervalModelEquiv :
    HomotopyEquiv interval ((zeroDifferentialFunctor FiniteInterval.shape).obj intervalRows.H) :=
  intervalRows.homotopyEquiv

/-- The model's middle endomorphism ring retains the nonzero integer scalar. -/
lemma interval_scalar_two_nonzero : scalar 2 ≠ 0 :=
  scalar_ne_zero 2 (by omega)

/-- The actual boundary section at the middle can be changed by the integer scalar two. -/
def shear : ∀ i : Fin 3, intervalRows.H i ⟶ intervalRows.B i := by
  intro i
  fin_cases i
  · exact 0
  · exact scalar 2
  · exact 0

/-- The changed section is homotopic to the original, with the original model projection. -/
def shearSectionHomotopy :
    Homotopy intervalRows.section ((intervalRows.changeBoundary shear).section) :=
  intervalRows.changeBoundary_sectionHomotopy shear

/-- The native projection remains exactly the original matrix projection. -/
lemma shear_projection :
    (intervalRows.changeBoundary shear).projection = intervalRows.projection :=
  intervalRows.changeBoundary_projection shear

/-- The shear increment retains the incoming coordinate and is nonzero. -/
lemma shear_increment_nonzero :
    shear 1 ≫ intervalRows.b 1 ≫ intervalRows.z 1 ≠ 0 := by
  intro h
  have hx := congrArg (fun f => f ≫ (biprod.fst ≫ biprod.fst)) h
  change scalar 2 ≫ biprod.inl ≫ biprod.inl ≫ biprod.fst ≫ biprod.fst = 0 ≫ _ at hx
  simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inl_fst,
    Category.comp_id, zero_comp] at hx
  exact interval_scalar_two_nonzero hx

/-- The two actual section maps are genuinely different before coefficient reduction. -/
lemma shear_section_ne :
    (intervalRows.changeBoundary shear).section ≠ intervalRows.section :=
  intervalRows.changeBoundary_section_ne shear 1 shear_increment_nonzero

end SplitNeighbourMatrixControls
