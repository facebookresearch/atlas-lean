# Conditional independence of a positive density factorizes

Let $X = (X_i)_{i \in V}$, with $V$ finite, be a random vector with a Lebesgue density $f$ on $\mathbb R^V$ that is positive and continuous on an open box $O = \times_{i \in V} O_i$ and vanishes outside $O$, and for $I \subseteq V$ let $f_I$ be the density of $X_I$, with $f_\emptyset = 1$. Let $A$, $B$, $C$ be disjoint subsets of $V$ with $A \cup B \cup C = V$ and $A$, $B$ nonempty. Conditional independence is meant in the sense of [regular conditional distributions](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md) and [independence of σ-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md).

**Theorem.**

1. If there are functions $g$ and $h$ with $f(x) = g(x_{A \cup C})\, h(x_{B \cup C})$ for every $x \in O$, then $X_A$ and $X_B$ are conditionally independent given $X_C$.
2. Suppose moreover that $f_{A \cup C}$, $f_{B \cup C}$ and $f_C$ are positive and continuous on the corresponding sub-boxes of $O$. If $X_A$ and $X_B$ are conditionally independent given $X_C$, then $f(x) = f_{A \cup C}(x_{A \cup C})\, f_{B \cup C}(x_{B \cup C}) / f_C(x_C)$ for every $x \in O$, so that $f$ factorizes as in 1.

## Expansion

Engelke and Hitz cite S. L. Lauritzen, *Graphical models*, Oxford University Press, 1996, Chapter 3 (not read; unverified), for this criterion (Appendix F, p. 29); no proof of it is read here.

## Depends on

- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

Dependencies not recorded.

## Sources

- S. L. Lauritzen, *Graphical models*, Oxford University Press, 1996, Chapter 3 (not read; unverified).
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the citation of Lauritzen for this criterion, in the proof of their Proposition 1 (Appendix F, pp. 28–29); the factorization through marginal densities as the meaning of conditional independence for positive continuous densities on a product space (13) (§2.3, p. 7). <https://arxiv.org/abs/1812.01734v2>
