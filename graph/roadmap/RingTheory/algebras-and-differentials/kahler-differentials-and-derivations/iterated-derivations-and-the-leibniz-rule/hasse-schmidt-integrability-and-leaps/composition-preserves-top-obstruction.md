# Right composition by a logarithmic sequence preserves the final obstruction

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $I$ an ideal of $A$. Let $n\ge 1$ be an integer, and let $D$ and $E$ be Hasse–Schmidt derivations of $A$ over $k$ of length $n$. Suppose $D_i(I)\subseteq I$ for each $0\le i<n$, and suppose $E$ is $I$-logarithmic. Set $D'=D\circ E$, with the coefficient maps of $E$ acting first in each composition.

Then $D'_i(I)\subseteq I$ for each $0\le i<n$, and

$$D'_n=D_n+H,\qquad H=\sum_{j=1}^n D_{n-j}\circ E_j.$$

Here $H$ is a $k$-linear differential operator with $H(I)\subseteq I$. Thus $D'_n$ preserves $I$ if and only if $D_n$ does. For $n=1$, the lower-index preservation condition concerns only the identity component.

## Depends on

- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Series maps and the group law for higher derivations](composition.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md), for the coefficient formula: every term other than $D_i\circ E_0$ at index $i\le n$ uses a component of $D$ of index less than $n$.
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the differential-operator property of the components; sums and compositions of differential operators are differential operators.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1 (2019), see §1.1, Lemma 1.15, p. 5, and §1, the observation following Definition 1.1, p. 2.
