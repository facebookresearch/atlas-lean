/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.HypergeometricNIntegrality

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted

open MetaMathlibExt.HypergeometricNIntegrality

/-!
# Christol's criterion and the least hypergeometric rescaling

Wanted statements for E. Delaygue, T. Rivoal and J. Roques, *On
Dwork's `p`-adic formal congruences theorem and hypergeometric
mirror maps*, Mem. Amer. Math. Soc. **246** (2017), no. 1163,
Theorems 3 and 4 (§2.1).  Theorem 3 is Christol's criterion
(G. Christol, *Fonctions hypergéométriques bornées*, Groupe de
Travail d'Analyse Ultramétrique **14** (1986–1987), exp. 8, 1–16),
in the form stated by Delaygue–Rivoal–Roques; their §5.1 derives it
from Christol's Proposition 1, whose original hypotheses are more
restrictive.  All definitions are in
`MathlibExt.Analysis.SpecialFunctions.HypergeometricNIntegrality`.

The proofs are deferred: they need `p`-adic valuation estimates for
rational Pochhammer symbols (Delaygue–Rivoal–Roques, §5), which are
not yet in the library.

Statement notes:

* `NIntegral` requires a *positive* rescaling constant.  The
  source's introductory "there exists `c ∈ ℚ`" cannot include
  `c = 0`, which trivialises the notion, and its least constant is
  taken over positive rationals.
* The source defines its least constant `C_{α,β}` as the least
  positive good scaling.  Theorem 4 is therefore stated as:
  `K • baseConstant` (resp. `baseConstant` itself) is a good scaling
  and is below every positive good scaling.  The source's stronger
  parenthetical that the good scalings are exactly the integer
  multiples of the least one is not included.
* `lambda` counts parameters with `p ∤ den`, the rational form of
  the source's `ℤₚ`-membership count.
-/

end MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted
