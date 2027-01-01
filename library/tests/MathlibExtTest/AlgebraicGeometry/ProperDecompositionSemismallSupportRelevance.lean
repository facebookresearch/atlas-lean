/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProperDecompositionSemismallSupportRelevance

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Tests for the relevance of the supports of a semismall direct image

The stalks of the direct image of a constant sheaf along a closed immersion vanish above the degree
in which the sheaf is placed. A direct summand of `Rf_* ℚ_X[d]` has zero stalk in degree `-s` over
a point where the relevance inequality is strict, and over a point with fibre of Krull dimension
zero a support satisfying the inequality has full dimension.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves ProperDecomposition
open WantedExt.AlgebraicGeometry.ProperDecompositionWanted

namespace MathlibExtTest.AlgebraicGeometry.ProperDecompositionSemismallSupportRelevance

attribute [local instance] HasDerivedCategory.standard

/-- For a closed immersion the fibres have Krull dimension at most zero, so the stalks vanish above
the degree in which the sheaf is placed. -/
example (k : Type) [Field k] (X Y : ComplexScheme) [IsComplexVariety Y] (f : X ⟶ Y)
    [IsClosedImmersion f.left] (d : ℕ) (p : space Y) (i : ℤ) (hi : -(d : ℤ) < i) :
    IsZero (((DerivedCategory.homologyFunctor _ i).obj
      (ConstructibleComplexes.normalizedDirectImage k X Y f d)).presheaf.stalk p) := by
  refine isZero_stalk_homology_normalizedDirectImage k X Y f d p 0 ?_ i (by push_cast; omega)
  refine (pullback.snd f.left p.hom).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans ?_
  have h : topologicalKrullDim (Spec (.of ℂ)) = ringKrullDim ℂ :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℂ
  rw [h, ringKrullDim_eq_zero_of_field]
  rfl

section Summand

variable (X Y : ComplexScheme) [IsComplexVariety X] [IsComplexVariety Y] [PerverseSheafTheory Y]
  (d : ℕ) [SmoothOfRelativeDimension d X.hom] (f : X ⟶ Y) [IsProper f.left]
  (P : PerverseSheaf Y) [Simple P]
  (a : (perverseAmbient Y).obj P ⟶ ConstructibleComplexes.normalizedDirectImage ℚ X Y f d)
  [IsSplitMono a] (S : ComplexScheme) [IsComplexVariety S] (s : ℕ)
  [SmoothOfRelativeDimension s S.hom] (i : S ⟶ Y) [IsImmersion i.left] (p : space S)

include X a S

/-- Over a point where the relevance inequality is strict, the summand has zero stalk in
degree `-s`. -/
example (n : ℕ) (hfiber : topologicalKrullDim (pointFiber f ((spaceMap i) p)) =
      ((n : ℕ∞) : WithBot ℕ∞)) (h : 2 * n + s < d) :
    IsZero (((DerivedCategory.homologyFunctor _ (-(s : ℤ))).obj
      ((perverseAmbient Y).obj P)).presheaf.stalk ((spaceMap i) p)) := by
  by_contra hstalk
  exact h.ne (semismall_support_relevance X Y d f P a S s n i p hstalk hfiber h.le)

/-- Over a point with fibre of Krull dimension zero, the support has dimension `d`. -/
example (hstalk : ¬ IsZero (((DerivedCategory.homologyFunctor _ (-(s : ℤ))).obj
      ((perverseAmbient Y).obj P)).presheaf.stalk ((spaceMap i) p)))
    (hfiber : topologicalKrullDim (pointFiber f ((spaceMap i) p)) = 0) (h : s ≤ d) : s = d := by
  simpa using semismall_support_relevance X Y d f P a S s 0 i p hstalk (by simpa using hfiber)
    (by simpa using h)

end Summand

end MathlibExtTest.AlgebraicGeometry.ProperDecompositionSemismallSupportRelevance
