/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.IlluminationFiniteMinimum
public import MathlibExt.Geometry.Convex.IlluminationInteriorCovering
public import MathlibExt.Geometry.Convex.IlluminationInteriorEquivalence
public import MathlibExt.Geometry.Convex.IlluminationUniformInteriorCovering
public import MathlibExt.Geometry.Convex.UniformSymmetricExternalIllumination
public import MathlibExt.Geometry.Convex.IlluminationHomothetEquivalence
public import MathlibExt.Geometry.Convex.CoveringHomothetInteriorEquivalence
import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Convex.HadwigerCoveringLassak1984SymmetricExactValue

/-!
# Known Hadwiger covering and illumination statements with unproved Lean payloads

These private `ProofWanted` records supply no proof of their payloads.
They import only canonical geometry, not an open conjecture or its Results.

Proved targets (`lassak1984SymmetricExactValue`) are re-exported via the module header
above.
-/

@[expose] public section

namespace ConvexCovering

/-- **Papadoperakis's bound for Hadwiger's covering problem in dimension 3.** Every convex body
$K \subseteq \mathbb{R}^3$ is covered by $16$ translates of its interior $\operatorname{int} K$,
repetitions allowed.

Source: Papadoperakis (1999), reported in Arman, Bondarenko and Prymak,
arXiv:2404.00547v1, introduction. -/
theorem_wanted papadoperakis1999UpperBound : UniformInteriorTranslateBound 3 16

/-- **Prymak's bound for Hadwiger's covering problem in dimension 3.** Every convex body
$K \subseteq \mathbb{R}^3$ is covered by $14$ translates of its interior $\operatorname{int} K$,
repetitions allowed.

Source: Prymak (2023), arXiv:2112.10698; reported in Arman, Bondarenko and Prymak,
arXiv:2404.00547v1, introduction. -/
theorem_wanted prymak2023UpperBound : UniformInteriorTranslateBound 3 14

end ConvexCovering
