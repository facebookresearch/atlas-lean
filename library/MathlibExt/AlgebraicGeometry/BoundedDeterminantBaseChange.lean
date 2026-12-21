/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Scalar extension of a bounded finite-projective presentation

Termwise extension of scalars preserves finite projective modules and zero terms. It need not
reflect zero terms, so the target degree list is obtained by filtering the source list.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants BoundedScalarDeterminants DeterminantZeroUnits
open AffineDerivedCoefficientModules
open scoped TensorProduct

variable {R S : CommRingCat.{0}} (g : R ⟶ S) (C : BoundedProjectiveDeterminants.Complex R)

/-- The termwise scalar extension of a bounded complex `C` of finite projective `R`-modules along a
ring map `g : R ⟶ S`: the complex with terms `S ⊗_R C^i` and differentials induced by those of
`C`, which is again bounded with finite projective terms. -/
@[expose] def extended : BoundedProjectiveDeterminants.Complex S where
  cochain := scalarComplex g C.cochain
  bounded := by
    obtain ⟨a, b, h⟩ := C.bounded
    exact ⟨a, b, fun i hi ↦ (ModuleCat.extendScalars g.hom).map_isZero (h i hi)⟩
  finite i := by
    let := g.hom.toAlgebra
    exact inferInstanceAs (Module.Finite S (S ⊗[R] C.cochain.X i))
  projective i := by
    let := g.hom.toAlgebra
    exact inferInstanceAs (Module.Projective S (S ⊗[R] C.cochain.X i))

/-- For a ring map $R \to S$ and a bounded complex $C$ of finite projective $R$-modules, take the
complex with terms $S \otimes_R C^i$ and differentials induced by those of $C$. Its comparison with
termwise scalar extension is the identity. Its ordered degree list retains precisely the source
degrees $i$ for which $S \otimes_R C^i$ is nonzero. -/
@[expose] def scalarPresentation : ScalarPresentation g C where
  target := extended g C
  cochain := Iso.refl _
  support := by
    classical
    apply List.SortedLT.eq_of_mem_iff
    · exact ((support_finite R C).toFinset.sortedLT_sort.pairwise.filter _).sortedLT
    · exact (support_finite S (extended g C)).toFinset.sortedLT_sort
    · intro i
      simp only [nonzeroDegrees, List.mem_filter, degrees, Finset.mem_sort,
        Set.Finite.mem_toFinset, support, Set.mem_ofPred_eq, decide_eq_true_eq]
      exact ⟨And.right, fun h ↦
        ⟨fun hzero ↦ h ((ModuleCat.extendScalars g.hom).map_isZero hzero), h⟩⟩

/-- The comparison of `scalarPresentation g C` with termwise scalar extension is the identity: in
every degree it sends each element to itself. -/
theorem scalarPresentation_cochain_apply (i : ℤ) (x : (scalarComplex g C.cochain).X i) :
    ((scalarPresentation g C).cochain.hom.f i) x = x :=
  rfl

end MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange
