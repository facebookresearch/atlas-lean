/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.RepresentationTheory.Rep.Iso
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.FiniteResolution
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InfiniteDimension

/-!
# A torsion-free group of type FP∞ and infinite cohomological dimension

The elementary dyadic splits act faithfully on the rational half-line. Their
integral cubical complex resolves the trivial module: inside the inverse positive
monoid, elimination leaves just the identity vertex. Over the group ring a different
matching leaves one vertex and two cells in every positive degree. Disjointly
supported elements embed free abelian groups of arbitrary rank, ruling out each
finite projective dimension bound.

Statement provenance: UnsolvedMath v1.8.0, record UM-00700351, CC BY 4.0.

## References

* [K. S. Brown and R. Geoghegan, *An infinite-dimensional torsion-free FP∞ group*
  (Invent. Math. 77, 1984, pp. 367–381)][BrownGeoghegan1984] (not read; unverified).
* [K. S. Brown, *The geometry of rewriting systems: a proof of the Anick–Groves–Squier theorem*
  (1992, pp. 137–163)][Brown1992Rewriting] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TorsionFreeFPInfinityCohomologicalDimensionKourovka6Problem4Wanted

open CategoryTheory

/-- Kourovka 6.4 (R. Bieri): every torsion-free group of type `(FP)_∞` (the trivial `ℤG`-module `ℤ`
has a projective resolution by finitely generated `ℤG`-modules) has finite cohomological dimension
(`ℤ` has finite projective dimension over `ℤG`). -/
def torsionFreeFPInfinityFiniteCohomologicalDimension : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) →
    (∃ P : ProjectiveResolution ((Rep.toModuleMonoidAlgebra (k := ℤ) (G := G)).obj
        (Rep.trivial ℤ G ℤ)), ∀ i : ℕ, Module.Finite (MonoidAlgebra ℤ G) (P.complex.X i)) →
    ∃ n : ℕ, HasProjectiveDimensionLT
      ((Rep.toModuleMonoidAlgebra (k := ℤ) (G := G)).obj (Rep.trivial ℤ G ℤ)) n

/--
Resolved false: the Kourovka Archive answers 6.4 "No", citing Brown and Geoghegan (1984), An
infinite-dimensional torsion-free FP∞ group: some torsion-free group of type `(FP)_∞` has infinite
cohomological dimension. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 6.4 (R. Bieri); resolution: K. S. Brown and R. Geoghegan, An infinite-dimensional
torsion-free FP∞ group, Invent. Math. 77 (1984), 367-381, Kourovka Archive, Problem 6.4: No (Brown,
Geoghegan), https://doi.org/10.1007/BF01388451.
-/
public theorem torsionFreeFPInfinityFiniteCohomologicalDimension_refuted :
    ¬ torsionFreeFPInfinityFiniteCohomologicalDimension := by
  intro h
  obtain ⟨n, hn⟩ := h ThompsonPL.splitGroup ThompsonPL.not_isOfFinOrder
    ⟨ThompsonCubical.Morse.resolution, ThompsonCubical.Morse.resolution_finite⟩
  exact ThompsonPL.infinite_dimension n hn

end MathlibExt.GroupTheory.TorsionFreeFPInfinityCohomologicalDimensionKourovka6Problem4Wanted
