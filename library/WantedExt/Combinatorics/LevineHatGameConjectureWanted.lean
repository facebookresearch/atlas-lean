/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Levine's two-player hat game conjecture ($C_{99} = 7/20$)

Records Conjecture 2 of Buhler et al. (2021) that the supremum winning probability in Levine's
two-player hat game is $7/20$ (optimization constant `99a`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LevineHatGameConjectureWanted

/-- **Levine's two-player hat game conjecture.** For every stack height $h \ge 1$ and every pair
of strategies $f, g : \{\mathrm{false}, \mathrm{true}\}^h \to \operatorname{Fin} h$
(where each player sees the other player's stack of $h$ fair random black/white hats and names a
position in their own stack, winning if both named hats are `true`), the number of winning pairs
$(X, Z)$ out of the $4^h$ equally likely configurations is at most $\frac{7}{20} \cdot 4^h$,
written in exact integer form as $20 \cdot |\{(X, Z) : X(f(Z)) = \mathrm{true} \land Z(g(X)) =
\mathrm{true}\}| \le 7 \cdot 4^h$.

Combined with the proved lower bound $7/20$ (Theorem 2 of Buhler et al., 2021), this universal
upper bound is equivalent to $C_{99} = 7/20$ (Conjecture 2 of Buhler et al., 2021). As of
13 December 2026, *Optimization Constants in Mathematics* (constant 99a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the best refereed upper bound
$81/224 \approx 0.36160\ldots$ (Buhler et al., 2021) and 2026 unrefereed computer-assisted
preprints down to $1785064249/5079674880 \approx 0.35141\ldots$, while $C_{99} = 7/20$ remains
open; this `theorem_wanted` target neither proves nor assumes it.

Source: J. Buhler, C. Freiling, R. Graham, J. Kariv, J. R. Roche, M. Tiefenbruck, C. Van Alten and
D. Yeroshkin, *On Levine's notorious hat puzzle*, Integers **21A** (2021), Paper A8,
arXiv:1407.4711; N. Alon, E. Friedgut, G. Kalai and G. Kindler, *The success probability in
Levine's hat problem, and independent sets in graphs*, SIAM J. Discrete Math. **37**(4) (2023),
2717–2729, https://doi.org/10.1137/22M1515975; D. Davis, P. Ivanisvili, T. Tao and contributors,
*Optimization Constants in Mathematics* (2026), constant 99a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/99a.md. -/
public theorem_wanted levineTwoPlayerHatConjecture (h : ℕ) (hh : 1 ≤ h)
    (f g : (Fin h → Bool) → Fin h) :
    20 * ((Finset.univ : Finset ((Fin h → Bool) × (Fin h → Bool))).filter
      fun p => p.1 (f p.2) = true ∧ p.2 (g p.1) = true).card ≤ 7 * 4 ^ h

end MathlibExt.Combinatorics.LevineHatGameConjectureWanted
