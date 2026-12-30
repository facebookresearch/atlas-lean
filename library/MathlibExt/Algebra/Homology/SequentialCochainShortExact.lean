/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitDifference
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# The Roos short exact sequence of a degreewise split inverse cochain tower

For an inverse tower of integer cochain complexes, chosen sections of the
bonding maps in every degree make the original Roos difference epic in
every degree. Evaluation and the native product comparison identify its
components with the differences of the degreewise towers. The original
limit inclusion and difference consequently form a short exact sequence.
Exact products are not needed for this cochain-level assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- Native degreewise limits lift countable products from the original
category to its integer cochain complexes. -/
instance sequentialCochainCountableProducts : HasCountableProducts (CochainComplex C ℤ) where
  out J := by infer_instance

/-- The original inverse tower evaluated in one cochain degree. -/
abbrev sequentialDegreeTower (i : ℤ) : ℕᵒᵖ ⥤ C :=
  T ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) i

/-- Evaluation of the original product is the native product of the
original cochain terms. -/
def sequentialProductDegreeIso (i : ℤ) :
    (sequentialProduct T).X i ≅ sequentialProduct (sequentialDegreeTower T i) :=
  sequentialProductFunctorIso (HomologicalComplex.eval C (ComplexShape.up ℤ) i) T

/-- The degreewise product comparison retains each original product
projection of cochain complexes. -/
@[reassoc (attr := simp)]
theorem sequentialProductDegreeIso_hom_π (i : ℤ) (n : ℕ) :
    (sequentialProductDegreeIso T i).hom ≫
        Pi.π (fun n : ℕ => (T.obj (op n)).X i) n =
      (Pi.π (fun n : ℕ => T.obj (op n)) n).f i :=
  sequentialProductFunctorIso_hom_π
    (HomologicalComplex.eval C (ComplexShape.up ℤ) i) T n

/-- The component of the original cochain difference reads the same
identity-minus-shift difference of the original term tower. -/
theorem sequentialProductDegreeIso_difference (i : ℤ) :
    (sequentialDifference T).f i ≫ (sequentialProductDegreeIso T i).hom =
      (sequentialProductDegreeIso T i).hom ≫
        sequentialDifference (sequentialDegreeTower T i) :=
  sequentialProductFunctorIso_difference
    (HomologicalComplex.eval C (ComplexShape.up ℤ) i) T

variable
  (s : ∀ (n : ℕ) (i : ℤ),
    (T.obj (op n)).X i ⟶ (T.obj (op (n + 1))).X i)
  (hs : ∀ (n : ℕ) (i : ℤ),
    s n i ≫ (T.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _)

include s hs in
/-- Chosen sections of the original bonding maps make each component
of the original cochain difference epic. -/
theorem sequentialCochainDifference_epi_f (i : ℤ) :
    Epi ((sequentialDifference T).f i) := by
  let e := sequentialProductDegreeIso T i
  have he : (sequentialDifference T).f i =
      e.hom ≫ sequentialDifference (sequentialDegreeTower T i) ≫ e.inv := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact sequentialProductDegreeIso_difference T i
  haveI : Epi (sequentialDifference (sequentialDegreeTower T i)) :=
    epi_sequentialDifference_of_sections
      (sequentialDegreeTower T i) (fun n => s n i) (fun n => hs n i)
  rw [he]
  infer_instance

include s hs in
/-- The actual cochain difference is epic, since every original
component has the earned section property. -/
theorem sequentialCochainDifference_epi : Epi (sequentialDifference T) := by
  haveI : ∀ i : ℤ, Epi ((sequentialDifference T).f i) :=
    sequentialCochainDifference_epi_f T s hs
  constructor
  intro Z f g h
  apply HomologicalComplex.Hom.ext
  funext i
  apply (cancel_epi ((sequentialDifference T).f i)).1
  simpa only [HomologicalComplex.comp_f] using
    congrArg (fun k => k.f i) h

/-- Products and kernels give the original inverse cochain tower a
limit, through the native Roos kernel cone. -/
theorem sequentialCochainHasLimit : HasLimit T :=
  hasLimit_of_sequential_product_and_kernel T

include s hs in
/-- The original limit inclusion and identity-minus-shift difference
form a literal cochain short exact sequence. -/
theorem sequentialCochainRoos_shortExact [HasLimit T] :
    (sequentialLimitShortComplex T).ShortExact := by
  haveI : Epi (sequentialDifference T) := sequentialCochainDifference_epi T s hs
  exact ShortComplex.ShortExact.mk' (sequentialLimitShortComplex_exact T)
    (inferInstance : Mono (sequentialLimitToProduct T))
    (inferInstance : Epi (sequentialDifference T))

/-- The first short-exact map retains every original inverse-limit leg. -/
@[reassoc (attr := simp)]
theorem sequentialCochainRoos_f_π [HasLimit T] (n : ℕ) :
    (sequentialLimitShortComplex T).f ≫
        Pi.π (fun n : ℕ => T.obj (op n)) n = limit.π T (op n) :=
  sequentialLimitToProduct_π T n

/-- The second short-exact map retains the original subtraction
convention at every tower coordinate. -/
@[reassoc (attr := simp)]
theorem sequentialCochainRoos_g_π [HasLimit T] (n : ℕ) :
    (sequentialLimitShortComplex T).g ≫
        Pi.π (fun n : ℕ => T.obj (op n)) n =
      Pi.π (fun n : ℕ => T.obj (op n)) n -
        Pi.π (fun n : ℕ => T.obj (op n)) (n + 1) ≫
          T.map (homOfLE (Nat.le_succ n)).op :=
  sequentialDifference_π T n

end HomologicalComplex
