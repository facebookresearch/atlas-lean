# Time reversal of a finite random walk

Let $n\ge 1$ be an integer and let $X_1,\ldots,X_n$ be independent real
random variables on a probability space with a common law. Write $S_0=0$
and $S_j=\sum_{i=1}^j X_i$ for $1\le j\le n$. Define the reversed walk by
$R_j=S_n-S_{n-j}$ for $0\le j\le n$.

The vectors $(R_0,\ldots,R_n)$ and $(S_0,\ldots,S_n)$ have the same joint
law on $\mathbb R^{n+1}$ for every common increment law.

## Depends on

- [Partial sums of a random walk](../../../drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Equality in distribution on possibly different measure spaces](../../../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Law of a composition](../../../../foundations/laws-of-random-variables-and-identical-distribut/has-law-comp.md)

## Expansion

Check the joint law of the increments in reverse order. Verify that their
partial sums give every coordinate of $R$, including both endpoints, and
that the partial sum map is Borel measurable. Allow asymmetric increments.

## Sources

The result is derived here using the linked definitions of partial sums,
independence and equality in distribution.
