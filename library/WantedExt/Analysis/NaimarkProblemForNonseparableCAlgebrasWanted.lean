/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Batteries.Util.ProofWanted

noncomputable section

open scoped ComplexConjugate

namespace MathlibExt.Analysis.NaimarkProblemForNonseparableCAlgebrasWanted

universe u

/-- A bundled complex Hilbert space in universe `u`: a carrier type with a normed additive group
structure, a complex inner product space structure, and completeness. -/
structure ComplexHilbertSpace where
  /-- The underlying type of the Hilbert space. -/
  Carrier : Type u
  normedAddCommGroup : NormedAddCommGroup Carrier
  innerProductSpace : InnerProductSpace ℂ Carrier
  completeSpace : CompleteSpace Carrier

attribute [instance] ComplexHilbertSpace.normedAddCommGroup
  ComplexHilbertSpace.innerProductSpace ComplexHilbertSpace.completeSpace

/-- A representation of `A` on `H`: a non-unital star algebra homomorphism over `ℂ` from `A` to the
bounded operators on `H`. Nondegeneracy is not required. -/
abbrev Representation (A : Type u) [NonUnitalCStarAlgebra A]
    (H : ComplexHilbertSpace.{u}) :=
  A →⋆ₙₐ[ℂ] (H.Carrier →L[ℂ] H.Carrier)

/-- The submodule `M` is invariant under every operator `π a`; `M` need not be closed. -/
def IsInvariant {A : Type u} [NonUnitalCStarAlgebra A]
    {H : ComplexHilbertSpace.{u}} (π : Representation A H)
    (M : Submodule ℂ H.Carrier) : Prop :=
  ∀ (a : A) (x : H.Carrier), x ∈ M → π a x ∈ M

/-- `π` is irreducible: it is not the zero representation, and every closed invariant submodule is
`⊥` or `⊤`. -/
def IsIrreducible {A : Type u} [NonUnitalCStarAlgebra A]
    {H : ComplexHilbertSpace.{u}} (π : Representation A H) : Prop :=
  (∃ (a : A) (x : H.Carrier), π a x ≠ 0) ∧
    ∀ M : Submodule ℂ H.Carrier,
      IsClosed (M : Set H.Carrier) → IsInvariant π M → M = ⊥ ∨ M = ⊤

/-- `π` and `ρ` are unitarily equivalent: some surjective linear isometry `U` from `H` to `K`
satisfies `U (π a x) = ρ a (U x)` for all `a` and `x`. -/
def UnitarilyEquivalent {A : Type u} [NonUnitalCStarAlgebra A]
    {H K : ComplexHilbertSpace.{u}} (π : Representation A H) (ρ : Representation A K) : Prop :=
  ∃ U : H.Carrier ≃ₗᵢ[ℂ] K.Carrier,
    ∀ (a : A) (x : H.Carrier), U (π a x) = ρ a (U x)

/-- Any two irreducible representations of `A` on Hilbert spaces in universe `u` are unitarily
equivalent; this holds vacuously when there are none. -/
def AllIrreducibleRepresentationsEquivalent (A : Type u)
    [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (H K : ComplexHilbertSpace.{u}) (π : Representation A H) (ρ : Representation A K),
    IsIrreducible π → IsIrreducible ρ → UnitarilyEquivalent π ρ

/-- The compact bounded operators on `H`, as a subtype of `H.Carrier →L[ℂ] H.Carrier`. -/
abbrev CompactOperators (H : ComplexHilbertSpace.{u}) :=
  {T : H.Carrier →L[ℂ] H.Carrier // IsCompactOperator T}

/-- A hand-encoded `*`-isomorphism from `A` onto the compact operators on `H`: a bijection that
preserves zero, addition, multiplication (as composition), complex scalar multiplication, and
`star` (as the adjoint), each stated on the underlying operators. -/
structure CompactOperatorAlgebraEquiv (A : Type u)
    [NonUnitalCStarAlgebra A] (H : ComplexHilbertSpace.{u}) where
  /-- The underlying bijection from `A` to the compact operators on `H`. -/
  toEquiv : A ≃ CompactOperators H
  map_zero : ((toEquiv 0 : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) = 0
  map_add : ∀ a b : A,
    ((toEquiv (a + b) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      (toEquiv a : H.Carrier →L[ℂ] H.Carrier) +
        (toEquiv b : H.Carrier →L[ℂ] H.Carrier)
  map_mul : ∀ a b : A,
    ((toEquiv (a * b) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      (toEquiv a : H.Carrier →L[ℂ] H.Carrier) ∘L
        (toEquiv b : H.Carrier →L[ℂ] H.Carrier)
  map_smul : ∀ (c : ℂ) (a : A),
    ((toEquiv (c • a) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      c • (toEquiv a : H.Carrier →L[ℂ] H.Carrier)
  map_star : ∀ a : A,
    ((toEquiv (star a) : CompactOperators H) : H.Carrier →L[ℂ] H.Carrier) =
      ContinuousLinearMap.adjoint (toEquiv a : H.Carrier →L[ℂ] H.Carrier)

/-- `A` is isomorphic, in the sense of `CompactOperatorAlgebraEquiv`, to the compact operators on
some Hilbert space in universe `u`. -/
def IsAlgebraOfCompactOperators (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ H : ComplexHilbertSpace.{u}, Nonempty (CompactOperatorAlgebraEquiv A H)

/-- Naimark's problem for nonseparable algebras as encoded: every possibly non-unital C*-algebra `A`
in universe `u` that is not separable, and whose irreducible representations on Hilbert spaces
in universe `u` are all unitarily equivalent, satisfies `IsAlgebraOfCompactOperators`. -/
def statement : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (_hA : ¬ TopologicalSpace.SeparableSpace A)
    (_hπ : AllIrreducibleRepresentationsEquivalent A),
    IsAlgebraOfCompactOperators A

/--
The negation of `statement`, as a statement: there is a non-separable, possibly non-unital
C*-algebra `A` in universe `u` whose irreducible representations on Hilbert spaces in universe `u`
are all unitarily equivalent (`AllIrreducibleRepresentationsEquivalent`), and which is not
isomorphic to the compact operators on any Hilbert space in universe `u`
(`IsAlgebraOfCompactOperators`).

Akemann and Weaver (2004) construct, assuming the diamond principle, "which is known to be
consistent with but not provable from the standard axioms of set theory", a C*-algebra that "has
only one irreducible representation up to unitary equivalence but is not isomorphic to the algebra
of compact operators on any Hilbert space" (abstract), and write: "Presumably, the existence of a
counterexample to Naimark's problem is independent of ZFC, but we have not yet been able to show
this" (introduction): C. Akemann and N. Weaver, *Consistency of a counterexample to Naimark's
problem*, Proc. Natl. Acad. Sci. USA 101 (2004), no. 20, 7522–7525.

OpenAI's preprint *A counterexample to Naimark's problem in ZFC* (OpenAI Math Release, 24 September
2026), an unrefereed manuscript, writes in its abstract: "We construct in ZFC a unital
infinite-dimensional simple complex C*-algebra with a faithful tracial state whose nonzero
irreducible representations are all unitarily equivalent. This gives a negative answer to Naimark's
problem without additional set-theoretic assumptions."
Source: <https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-counterexample-to-Naimarks-problem-in-ZFC-September-24-2026>.
R. Tanaka, *A separably representable counterexample to Naimark's problem in ZFC*, arXiv:2609.26930
(2026), is another unrefereed preprint.

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 231fff3d), which we have not read; we have not checked the statement against a source. -/
theorem_wanted statement_refuted : ¬ statement

end MathlibExt.Analysis.NaimarkProblemForNonseparableCAlgebrasWanted
