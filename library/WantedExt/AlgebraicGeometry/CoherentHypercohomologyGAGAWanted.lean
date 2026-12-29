/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.CoherentAnalyticHypercohomology

/-!
# The analytic realization of smooth proper complex schemes

The objects and comparison are fixed in MathlibExt by the actual normalized
analytic module pullback. For a smooth proper complex scheme, ask for the
normalized analytic realization and the exactness of the analytic pullback.

The bijectivity of the resulting comparison on bounded complexes with finitely
presented terms, `comparison_bijective`, takes both as assumptions and is proved
in `MathlibExt.AlgebraicGeometry.CoherentHypercohomologyGAGA`.

References: J.-P. Serre, *Géométrie algébrique et géométrie analytique*,
Ann. Inst. Fourier 6 (1956), 1–42, Théorème 1 (projective case),
https://doi.org/10.5802/aif.59; A. Grothendieck, SGA 1, Exposé XII,
Théorème 4.2 (proper case; Théorème 4.4 is the equivalence of categories).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.AnalyticRealization

/-- Construct the pointwise normalized analytic realization for a smooth proper
scheme; the carrier and holomorphic sheaf are fixed in MathlibExt. -/
public def_wanted smoothProperAnalyticRealization
    (X : ComplexScheme) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] :
    Σ a : AnalyticManifold X d, @RegularFunctions X d a

/-- Exactness of analytification: let $X$ be a scheme over $\mathbb{C}$ that is smooth of relative
dimension $d$ and proper, with a chosen complex manifold structure of dimension $d$ on its complex
points for which regular functions are holomorphic (`AnalyticManifold X d`, `RegularFunctions X d`).
Then the pullback of $\mathcal{O}_X$-modules to modules over the sheaf of holomorphic functions,
along the analytic-to-algebraic map, preserves finite limits. -/
public def_wanted analyticPullback_preservesFiniteLimits
    (X : ComplexScheme) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
    [AnalyticManifold X d] [RegularFunctions X d] :
    PreservesFiniteLimits (pullback X d)

end WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted
