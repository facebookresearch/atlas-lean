/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.SteinerRatio

/-!
# Gilbert–Pollak conjecture for the Euclidean Steiner ratio

Records the open Gilbert–Pollak conjecture `steinerRatioConstant = √3 / 2` (optimization constant
`43a`, written $C_{43}$ on that catalogue page) as a `theorem_wanted` target against
`MathlibExt.Geometry.SteinerRatio.GilbertPollakConjecture`.
-/

@[expose] public section

namespace MathlibExt.Geometry.GilbertPollakConjectureWanted

open MathlibExt.Geometry.SteinerRatio

/-- **Gilbert–Pollak conjecture for the Euclidean Steiner ratio.** The Steiner ratio constant
of the Euclidean plane (catalogue entry 43a, written $C_{43}$ there) is the infimum over finite
sets $V \subseteq \mathbb{R}^2$ of at least two points of the ratio of the Steiner minimal tree
length of $V$ to the minimum spanning tree length of $V$. The conjecture states that this constant
equals $\sqrt{3} / 2$ (`GilbertPollakConjecture`).

The upper bound `steinerRatioConstant ≤ Real.sqrt 3 / 2` is proved in
`MathlibExt.Geometry.SteinerRatio`. As of 13 December 2026, *Optimization Constants in
Mathematics* (constant 43a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`)
records the unconditional published lower bound $0.824$ (Chung and Graham, 1985) and the
computer-assisted preprint bound $0.8559$ (Ke et al., arXiv:2601.22365, 2026), while the
Gilbert–Pollak conjecture remains open (an earlier 1990 proof claim by Du and Hwang was later
found incomplete). This `theorem_wanted` target neither proves nor assumes the conjecture.

Source: E. N. Gilbert and H. O. Pollak, *Steiner minimal trees*, SIAM Journal on Applied
Mathematics **16**(1) (1968), 1–29; F. R. K. Chung and R. L. Graham, *A new bound for Euclidean
Steiner minimal trees*, Annals of the New York Academy of Sciences **440**(1) (1985), 328–346;
Y. Ke, T. Huang, Y. Shu, D. He, J. Gai and L. Wang, *Towards Solving the Gilbert–Pollak Conjecture
via Large Language Models*, arXiv:2601.22365 (2026, preprint); D. Davis, P. Ivanisvili, T. Tao and
contributors, *Optimization Constants in Mathematics* (2026), constant 43a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/43a.md. -/
public theorem_wanted gilbertPollakConjecture_holds : GilbertPollakConjecture

end MathlibExt.Geometry.GilbertPollakConjectureWanted
