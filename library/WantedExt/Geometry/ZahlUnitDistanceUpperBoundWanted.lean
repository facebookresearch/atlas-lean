/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.Metric

@[expose] public section

namespace WantedExt.Geometry.ZahlUnitDistanceUpperBoundWanted

/-- **Zahl's upper bound for unit distances in three dimensions.** For every real $\varepsilon > 0$
there is a real constant $C_\varepsilon$ such that every finite set of $n \ge 1$ distinct points in
Euclidean $\mathbb{R}^3$ spans at most $C_\varepsilon n^{295/197 + \varepsilon}$ unit distances.
Here `unitDistNum` counts unordered pairs at Euclidean distance one. The constant may depend on
$\varepsilon$ but not on the set or on $n$; no assertion is made for $\varepsilon = 0$.

Source: J. Zahl, *Breaking the 3/2 Barrier for Unit Distances in Three Dimensions*, International
Mathematics Research Notices 2019, no. 20, 6235–6284, Theorem 1.1,
https://doi.org/10.1093/imrn/rnx336; corrected author's version,
https://arxiv.org/html/1706.05118v3, Theorem 1.1 and §6. See also M. Sharir and J. Zahl, erratum,
International Mathematics Research Notices 2023, no. 2, 1795–1800,
https://doi.org/10.1093/imrn/rnab119. -/
public theorem_wanted zahl_unit_distance_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (hn : 1 ≤ n) (hcard : P.card = n),
        (unitDistNum P : ℝ) ≤ C * (n : ℝ) ^ ((295 : ℝ) / 197 + ε)

end WantedExt.Geometry.ZahlUnitDistanceUpperBoundWanted
