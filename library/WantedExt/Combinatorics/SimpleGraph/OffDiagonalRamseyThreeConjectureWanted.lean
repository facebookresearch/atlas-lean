/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conjectured asymptotic constant for off-diagonal Ramsey numbers $R(3, k)$

Records the conjectured asymptotic limit $R(3, k) / (k^2 / \log k) \to 1/2$ (optimization
constant `17b`, Erdős problem #165) as a `theorem_wanted` target reusing `SimpleGraph.graphRamsey`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.OffDiagonalRamseyThreeConjectureWanted

/-- **Conjectured asymptotic constant for $R(3, k)$.** As $k \to \infty$, the normalized
off-diagonal Ramsey number $R(3, k) / (k^2 / \log k)$ converges to $1/2$, where $R(3, k)$ is
`SimpleGraph.graphRamsey 3 k` and $\log$ is the natural logarithm.

As of 13 December 2026, *Optimization Constants in Mathematics* (constant 17b, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the limsup upper bound $1$
(Shearer, 1983) and the liminf lower bound $1/2$ (Hefty, Horn, King and Pfender, arXiv:2510.19718,
2025, improving $1/3$ by Campos, Jenssen, Michelen and Sahasrabudhe, arXiv:2505.13371, 2025, and
$1/4$ by Bohman–Keevash and Fiz Pontiveros–Griffiths–Morris), noting that $1/2$ is conjectured to
be the true limit while both existence of the limit and the sharp constant remain open (Erdős
problem #165). This `theorem_wanted` target neither proves nor assumes the conjecture.

Source: J. B. Shearer, *A note on the independence number of triangle-free graphs*, Discrete Math.
**46** (1983), 83–87; J. H. Kim, *The Ramsey number $R(3, t)$ has order of magnitude $t^2 / \log
t$*,
Random Structures Algorithms **7** (1995), 173–207; M. Campos, M. Jenssen, M. Michelen and
J. Sahasrabudhe, *A new lower bound for the Ramsey numbers $R(3, k)$*, arXiv:2505.13371 (2025);
Z. Hefty, P. Horn, D. King and F. Pfender, *Improving $R(3, k)$ in just two bites*,
arXiv:2510.19718 (2025); D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants
in Mathematics* (2026), constant 17b at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/17b.md. -/
public theorem_wanted offDiagonalRamseyThree_asymptotic_half :
    Filter.Tendsto
      (fun k : ℕ => (SimpleGraph.graphRamsey 3 k : ℝ) / ((k : ℝ) ^ 2 / Real.log (k : ℝ)))
      Filter.atTop (nhds ((1 : ℝ) / 2))

end MathlibExt.Combinatorics.SimpleGraph.OffDiagonalRamseyThreeConjectureWanted
