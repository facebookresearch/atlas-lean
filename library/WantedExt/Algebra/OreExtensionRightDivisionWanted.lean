/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Span
public import MathlibExt.Algebra.OreExtension

/-!
# Right division and the left Ore property in univariate Ore rings

This module states `OreExtension.rightDivision_isPrincipalIdealRing_leftOre`: in the Ore
skew-polynomial ring `OreExtension K σ δ` over a division ring `K` with injective `σ`, right
division with remainder holds with a unique quotient and remainder, every left ideal is principal,
and the left Ore condition holds.
-/

public section

namespace OreExtension

/-- **Left Ore condition and skew field of fractions.** Let $K$ be a division ring,
$\sigma : K \to K$ an injective ring endomorphism and $\delta$ a left $\sigma$-derivation of $K$.
Then for all $P, Q \in K[\partial; \sigma, \delta]$ with $Q \neq 0$ there exist unique
$U, R \in K[\partial; \sigma, \delta]$ such that $P = U Q + R$ with $R = 0$ or
$\deg R < \deg Q$; every left ideal of $K[\partial; \sigma, \delta]$ is principal; and
$K[\partial; \sigma, \delta]$ satisfies the left Ore condition: for all nonzero $P, Q$ there exist
nonzero $U, V$ with $U P = V Q$.

Ore's localization theorem is `exists_isLeftSkewFieldOfFractions_iff`, with uniqueness
`IsLeftSkewFieldOfFractions.exists_ringEquiv`; with the left Ore condition above it gives
$K[\partial; \sigma, \delta]$ a left skew field of fractions $K(\partial; \sigma, \delta)$. That
$K[\partial; \sigma, \delta]$ is a domain is `OreExtension.isDomain_and_natDegree_mul`.

Source: as stated on the repository page
`graph/roadmap/Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/`
`left-ore-condition-and-skew-fraction-field.md`, which credits [Ø. Ore, *Theory of
non-commutative polynomials* (§1–§2)][ore1933theory] (not read; unverified) and [M. Bronstein and
M. Petkovšek, *An introduction to pseudo-linear algebra* (§2, Theorem
2.1)][bronstein1996introduction] (not read; unverified). -/
public theorem_wanted rightDivision_isPrincipalIdealRing_leftOre (K : Type*) [DivisionRing K]
    (σ : K →+* K) (δ : SigmaDerivation σ) (hσ : Function.Injective σ) :
    (∀ P Q : OreExtension K σ δ, Q ≠ 0 →
        ∃! UR : OreExtension K σ δ × OreExtension K σ δ,
          P = UR.1 * Q + UR.2 ∧ (UR.2 = 0 ∨ UR.2.natDegree < Q.natDegree)) ∧
      IsPrincipalIdealRing (OreExtension K σ δ) ∧
      ∀ P Q : OreExtension K σ δ, P ≠ 0 → Q ≠ 0 →
        ∃ U V : OreExtension K σ δ, U ≠ 0 ∧ V ≠ 0 ∧ U * P = V * Q

end OreExtension
