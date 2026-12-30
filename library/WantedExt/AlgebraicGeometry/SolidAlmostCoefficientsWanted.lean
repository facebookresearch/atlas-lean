/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Condensed.PerfectoidSolidCoefficientModels

/-!
# Analytic reflection for perfectoid integral coefficients

Anschuetz--Mann, *Descent for solid quasi-coherent sheaves on perfectoid
spaces*, arXiv:2403.01951v2, Section2.1/Definition2.4 and Section4.2.
The completed compact DG model `completedIntegralCompactModel` is constructed in
`MathlibExt.Condensed.CompletedIntegralCompactModel` given the analytic and adic reflections.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.SolidAlmostCoefficients

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.Condensed.SolidAnalyticModules
open MathlibExt.Condensed.PerfectoidSolidCoefficientModels

/-- Let $p$ be a prime and $(R, R^+)$ a perfectoid pair with $R \neq 0$; take the given derived
restriction data $E$ along $\mathbb{Z} \to R^+$ and along $\mathbb{Z}[T] \to R^+$, $T \mapsto a$,
for $a \in R^+$, and assume that the unit object $R^+$ is analytically complete (its restrictions
are derived $\mathbb{Z}$-solid and $\mathbb{Z}[T]$-solid). Then there is a reflection of the derived
category of condensed $R^+$-modules onto the analytically complete objects: an endofunctor with a
unit transformation whose values are analytically complete and through which every map to an
analytically complete object factors uniquely (`AnalyticReflection`). -/
public def_wanted integralAnalyticReflection
    (p : ℕ) [Fact p.Prime] (P : PerfectoidPair p) [Nontrivial P.ring]
    (E : RestrictionInput (IntegralRing p P) ⊤)
    (hUnit : IsAnalyticComplete (IntegralRing p P) ⊤ E
      (unitObject (IntegralRing p P))) :
    AnalyticReflection (IntegralRing p P) ⊤ E

end WantedExt.AlgebraicGeometry.SolidAlmostCoefficients
