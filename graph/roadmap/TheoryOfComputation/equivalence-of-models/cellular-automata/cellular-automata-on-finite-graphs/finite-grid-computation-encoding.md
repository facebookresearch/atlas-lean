# Turing computations on finite grids

The finite-graph satisfiability argument uses MSO descriptions of grids carrying Turing computations. The role of the prefix signature is to keep the orbit sentence fixed while the input machine changes.

## Depends on

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Monadic second-order logic on labeled graphs](mso-on-labeled-graphs.md)
- [Quantifier prefix signature of a prenex MSO formula](mso-quantifier-prefix-signature.md)
- [Finite and infinite grid minors in bounded-degree graphs](grid-minors-for-mso.md)

## Proof depends on

- [Halting on an initially empty tape](blank-tape-halting.md)
- [Halting at the rightmost visited tape cell](halting-at-the-rightmost-visited-cell.md)
- [From MSO to a local rule and an orbit formula on connected graphs](translate-mso-on-connected-graphs.md)

## Expansion

Identify the finite grid and its boundary, specify the initial and halting configurations in the tiling, and check the fixed prefix signature in the reduction. Establish an effective transformation taking each machine to one that halts at its rightmost ever visited cell on the empty tape if and only if the original machine halts on the empty tape.

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §4, pp. 154:15–154:16, discussion before Lemma 15 and Corollary 17, citing [17, Theorem 5.6].
- [Author’s full version](https://arxiv.org/abs/2404.16430v1), proof of Corollary 4, p. 21 (boundary condition).
