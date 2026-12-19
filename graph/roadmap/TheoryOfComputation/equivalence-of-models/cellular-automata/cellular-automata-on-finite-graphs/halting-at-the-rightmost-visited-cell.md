# Halting at the rightmost visited tape cell

The rectangle in the full proof of Corollary 4 encodes a computation whose head halts at the rightmost tape cell visited during the run. Ordinary halting on the empty tape has no condition on the head’s final position.

## Depends on

- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Halting on an initially empty tape](blank-tape-halting.md)

## Expansion

Establish the effective transformation of machines required by the reduction: given $M$, construct $M'$ so that $M$ halts on the empty tape if and only if $M'$, started on the empty tape, halts at its rightmost ever visited cell. Account for the blank-symbol convention in the cited proof. This condition is about cells visited, not just cells left nonblank.

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §4, Corollary 17, p. 154:16 (finite-graph satisfiability).
- [Author’s full version, arXiv:2404.16430v1](https://arxiv.org/abs/2404.16430v1), proof of Corollary 4, p. 21, final paragraph (the rightmost-cell transformation).
