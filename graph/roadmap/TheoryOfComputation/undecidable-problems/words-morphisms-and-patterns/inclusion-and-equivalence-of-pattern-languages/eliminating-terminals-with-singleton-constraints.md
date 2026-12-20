# Eliminating terminals with singleton regular constraints

Let $(\alpha,r_\alpha,\ell_\alpha)$ be a pattern with regular and length constraints over a nonempty finite alphabet $\Sigma$. There is a terminal-free pattern with regular and length constraints that generates the same erasing language and the same non-erasing language as the original triple.

For each terminal $a$ occurring in $\alpha$, the construction replaces its occurrences by a fresh variable $x_a$ and gives that variable the singleton regular language $\{a\}$. The length constraints are unchanged.

## Depends on

- [Pattern languages with regular and length constraints](pattern-languages-with-regular-and-length-constraints.md)

## Proof depends on

This construction has no separate proof prerequisites.

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, §4, the construction immediately before Corollary 16, p. 4:12, and its application just after the proof of Theorem 19, p. 4:14.
