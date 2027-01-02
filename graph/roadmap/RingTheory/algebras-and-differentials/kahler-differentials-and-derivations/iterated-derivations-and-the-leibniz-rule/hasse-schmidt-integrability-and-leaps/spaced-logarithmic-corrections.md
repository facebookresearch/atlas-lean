# A logarithmic integral spaced to start at a given index

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $I$ an ideal of $A$. Let $j\ge2$ and $L\ge j$ be integers, and let $\delta$ be a $k$-derivation of $A$ that lies in $\operatorname{IDer}_k(\log I;\lfloor L/j\rfloor)$, the set of [$I$-logarithmically integrable derivations](logarithmic-integrals.md) of that length. Then for each sign $\varepsilon\in\{1,-1\}$ there is an $I$-logarithmic [Hasse–Schmidt derivation](higher-derivations.md) $S$ of length $L$ such that

$$S_j=\varepsilon\delta\qquad\text{and}\qquad S_u=0\ \text{ for every }1\le u\le L\text{ not divisible by }j.$$

In particular $S_u=0$ for $1\le u<j$.

## Depends on

- [Logarithmic integrals of higher derivations](logarithmic-integrals.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)

## Proof depends on

- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), for the sign, the spacing and the truncation
- [Extending a spaced sequence to just before the next multiple](extending-across-a-gap-between-multiples.md), for the zero extension

## Expansion

First compare the statement with the cited lemma, definition and proof. The proof given with this page combines the linked pages.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, Lemma 1.13 with Definition 1.14, p. 5, for the sequence that is scaled by $-1$, spaced by $j$ and extended by zero, and the proof of Lemma 3.12, p. 18, for its truncation. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
- The choice of either sign, and the statement in this form, are derived here.
