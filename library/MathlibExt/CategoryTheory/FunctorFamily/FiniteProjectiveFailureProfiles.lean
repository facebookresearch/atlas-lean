/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficients
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientArrowDiagram
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureObjectProfiles

/-!
# Failure profiles on finite projective coefficient modules

For a family \(\alpha_i:F_i\Rightarrow G_i\) of natural transformations from
\(R\)-modules to a category \(E\), finite-projective failure support records
indices at which an actual finitely generated projective module has a component
failing a morphism property \(P\). This definition retains all such modules,
including the zero module, and makes no additivity or boundedness assumption.

When the coefficient functors are additive and \(P\) is stable under the
appropriate finite products or coproducts and arrow retracts, this support is
the canonical objectwise Arrow support at the rank-one free generator. Uniform
upper bounds over all finite projective modules and their actual boundary
witnesses are therefore equivalent to the existing objectwise bound and exact
degree at that generator. An empty support has no exact degree, even at zero.

The ring need not be commutative. The carrier and target-category universes
are independent; the generator uses a small linearly equivalent model of \(R\).
The full coefficient Arrow diagrams retain their original naturality squares.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uI uR vM uE vE

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {R : Type uR} [Ring R]
  {E : Type uE} [Category.{vE} E]

/-- **Finite-projective failure support.** An index \(i\) belongs precisely
when some finitely generated projective \(R\)-module \(M\) has
\(\alpha_{i,M}\) failing \(P\). The witness is an actual module and its two
finite-projective hypotheses, rather than a degree or an assumed failure type.

**Hypotheses.** \(R\) is a ring, \(E\) is an arbitrary category, and
\(F_i,G_i\) are functors from \(R\)-modules in the chosen carrier universe to
\(E\). The index set \(I\) has an independent universe. No additivity,
generator-size condition or upper bound is required by the definition.

Source: derived here. -/
def finiteProjectiveFailureSupport (P : MorphismProperty E)
    (F G : I → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i) : Set I :=
  {i | ∃ M : ModuleCat.{vM} R,
    Module.Finite R M ∧ Module.Projective R M ∧ ¬ P ((α i).app M)}

section Detection

variable [Small.{vM} R] [Preadditive E]

/-- **Product detection of the entire failure support.** Failure somewhere
on a finite projective module is exactly failure at the rank-one free
generator. The right side is the canonical objectwise support of the full
coefficient Arrow diagrams, including their maps.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, every \(F_i,G_i\) is additive, and \(P\) is stable under finite
products and arrow retracts. The generator is the small model of \(R\).

Source: derived here. -/
theorem finiteProjectiveFailureSupport_eq_objectSupport (P : MorphismProperty E)
    [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : I → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i)
    [instF : ∀ i, (F i).Additive] [instG : ∀ i, (G i).Additive] :
    finiteProjectiveFailureSupport P F G α =
      ArrowFailure.objectSupport P (fun i => (α i).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) := by
  apply Set.ext
  intro i
  change (∃ M : ModuleCat.{vM} R,
    Module.Finite R M ∧ Module.Projective R M ∧ ¬ P ((α i).app M)) ↔
      ¬ P ((α i).app (ModuleCat.of R (Shrink.{vM} R)))
  letI : (F i).Additive := instF i
  letI : (G i).Additive := instG i
  exact NatTrans.exists_finite_projective_failure_iff P (F i) (G i) (α i)

/-- **Coproduct detection of failure support.** The same finite-projective
support is detected at the rank-one free generator using coproduct stability.
This is the appropriate criterion for epimorphism properties.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, the coefficient functors are additive, and \(P\) is stable under
finite coproducts and arrow retracts. All natural coefficient maps are retained.

Source: derived here. -/
theorem finiteProjectiveFailureSupport_eq_objectSupport_coproduct
    (P : MorphismProperty E) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : I → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i)
    [instF : ∀ i, (F i).Additive] [instG : ∀ i, (G i).Additive] :
    finiteProjectiveFailureSupport P F G α =
      ArrowFailure.objectSupport P (fun i => (α i).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) := by
  apply Set.ext
  intro i
  change (∃ M : ModuleCat.{vM} R,
    Module.Finite R M ∧ Module.Projective R M ∧ ¬ P ((α i).app M)) ↔
      ¬ P ((α i).app (ModuleCat.of R (Shrink.{vM} R)))
  letI : (F i).Additive := instF i
  letI : (G i).Additive := instG i
  exact NatTrans.exists_finite_projective_failure_iff_coproduct P (F i) (G i) (α i)

/-- **Uniform product bounds are generator bounds.** All finite projective
components satisfy \(P\) in every degree \(n>d\) exactly when the rank-one
generator satisfies the canonical objectwise upper bound \(d\).

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, every \(F_n,G_n\) is additive, and \(P\) is stable under finite
products and arrow retracts. No uniform bound is assumed as an input.

Source: derived here. -/
theorem finiteProjective_holdsAbove_iff (P : MorphismProperty E)
    [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    (∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → P ((α n).app M)) ↔
      ArrowFailure.HoldsAboveAt P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d := by
  change (∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
    Module.Finite R M → Module.Projective R M → P ((α n).app M)) ↔
      ∀ n : ℕ, d < n → P ((α n).app (ModuleCat.of R (Shrink.{vM} R)))
  constructor
  · intro h n hn
    letI : (F n).Additive := instF n
    letI : (G n).Additive := instG n
    exact (NatTrans.property_app_on_finite_projectives_iff P (F n) (G n) (α n)).mp
      (h n hn)
  · intro h n hn
    letI : (F n).Additive := instF n
    letI : (G n).Additive := instG n
    exact (NatTrans.property_app_on_finite_projectives_iff P (F n) (G n) (α n)).mpr
      (h n hn)

/-- **Uniform coproduct bounds are generator bounds.** The canonical
objectwise bound at the generator is equivalent to the same strict upper
bound over every finite projective module.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, every coefficient functor is additive, and \(P\) is stable under
finite coproducts and arrow retracts. The zero module remains in the quantifier.

Source: derived here. -/
theorem finiteProjective_holdsAbove_iff_coproduct (P : MorphismProperty E)
    [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    (∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → P ((α n).app M)) ↔
      ArrowFailure.HoldsAboveAt P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d := by
  change (∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
    Module.Finite R M → Module.Projective R M → P ((α n).app M)) ↔
      ∀ n : ℕ, d < n → P ((α n).app (ModuleCat.of R (Shrink.{vM} R)))
  constructor
  · intro h n hn
    letI : (F n).Additive := instF n
    letI : (G n).Additive := instG n
    exact (NatTrans.property_app_on_finite_projectives_iff_coproduct
      P (F n) (G n) (α n)).mp (h n hn)
  · intro h n hn
    letI : (F n).Additive := instF n
    letI : (G n).Additive := instG n
    exact (NatTrans.property_app_on_finite_projectives_iff_coproduct
      P (F n) (G n) (α n)).mpr (h n hn)

/-- **Exact product degree has an actual finite-projective witness.** A
uniform upper bound \(d\) over finite projective modules together with a
failure on such a module in degree \(d\) is exactly the canonical objectwise
exact degree \(d\) at the rank-one generator. Failure-free objects do not
supply a boundary witness.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, the coefficient functors are additive, and \(P\) is stable under
finite products and arrow retracts. Bounds and failure witnesses occur in
the conclusion; neither is assumed as a hypothesis.

Source: derived here. -/
theorem finiteProjective_hasDimension_iff (P : MorphismProperty E)
    [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    ((∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → P ((α n).app M)) ∧
      d ∈ finiteProjectiveFailureSupport P F G α) ↔
      ArrowFailure.HasDimensionAt P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d := by
  change ((∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
    Module.Finite R M → Module.Projective R M → P ((α n).app M)) ∧
    d ∈ finiteProjectiveFailureSupport P F G α) ↔
      (ArrowFailure.HoldsAboveAt P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d ∧
      d ∈ ArrowFailure.objectSupport P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)))
  rw [finiteProjective_holdsAbove_iff (instF := instF) (instG := instG) P F G α d,
    finiteProjectiveFailureSupport_eq_objectSupport
      (instF := instF) (instG := instG) P F G α]

/-- **Exact coproduct degree retains the same boundary witness.** Uniform
validity of \(P\) above \(d\) on all finite projective modules and an actual
degree-\(d\) failure are equivalent to the canonical exact degree at the
generator. The statement retains the coproduct stability hypothesis.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, every coefficient functor is additive, and \(P\) is stable under
finite coproducts and arrow retracts. The degree is a natural number.

Source: derived here. -/
theorem finiteProjective_hasDimension_iff_coproduct (P : MorphismProperty E)
    [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    ((∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → P ((α n).app M)) ∧
      d ∈ finiteProjectiveFailureSupport P F G α) ↔
      ArrowFailure.HasDimensionAt P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d := by
  change ((∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
    Module.Finite R M → Module.Projective R M → P ((α n).app M)) ∧
    d ∈ finiteProjectiveFailureSupport P F G α) ↔
      (ArrowFailure.HoldsAboveAt P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)) d ∧
      d ∈ ArrowFailure.objectSupport P (fun n => (α n).coefficientArrowDiagram)
        (ModuleCat.of R (Shrink.{vM} R)))
  rw [finiteProjective_holdsAbove_iff_coproduct
    (instF := instF) (instG := instG) P F G α d,
    finiteProjectiveFailureSupport_eq_objectSupport_coproduct
      (instF := instF) (instG := instG) P F G α]

/-- **Empty finite-projective support has no exact product degree.** If every
finite projective component is free of failures, the generator has no exact
failure degree at any natural number, including zero.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, the coefficient functors are additive, and \(P\) is stable under
finite products and arrow retracts. The support is assumed empty, rather than
assigning a degree to a failure-free object.

Source: derived here. -/
theorem not_hasDimensionAt_of_finiteProjectiveFailureSupport_eq_empty
    (P : MorphismProperty E) [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive]
    (h : finiteProjectiveFailureSupport P F G α = ∅) (d : ℕ) :
    ¬ ArrowFailure.HasDimensionAt P (fun n => (α n).coefficientArrowDiagram)
      (ModuleCat.of R (Shrink.{vM} R)) d := by
  intro hd
  have hmem : d ∈ finiteProjectiveFailureSupport P F G α := by
    rw [finiteProjectiveFailureSupport_eq_objectSupport
      (instF := instF) (instG := instG) P F G α]
    exact hd.2
  rw [h] at hmem
  exact hmem

/-- **Empty finite-projective support has no exact coproduct degree.**
The failure-free family has no canonical exact degree at its generator,
even when a uniform bound of zero is available.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, the coefficient functors are additive, and \(P\) is stable under
finite coproducts and arrow retracts. The actual support is empty.

Source: derived here. -/
theorem not_hasDimensionAt_of_finiteProjectiveFailureSupport_eq_empty_coproduct
    (P : MorphismProperty E) [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive]
    (h : finiteProjectiveFailureSupport P F G α = ∅) (d : ℕ) :
    ¬ ArrowFailure.HasDimensionAt P (fun n => (α n).coefficientArrowDiagram)
      (ModuleCat.of R (Shrink.{vM} R)) d := by
  intro hd
  have hmem : d ∈ finiteProjectiveFailureSupport P F G α := by
    rw [finiteProjectiveFailureSupport_eq_objectSupport_coproduct
      (instF := instF) (instG := instG) P F G α]
    exact hd.2
  rw [h] at hmem
  exact hmem

end Detection

end CategoryTheory.FunctorFamily
