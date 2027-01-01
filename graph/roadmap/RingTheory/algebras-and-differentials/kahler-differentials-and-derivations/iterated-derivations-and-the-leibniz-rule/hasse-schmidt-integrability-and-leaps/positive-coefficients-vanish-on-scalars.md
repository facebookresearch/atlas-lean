# Positive Hasse–Schmidt coefficients vanish on base scalars

Let $k$ be a commutative ring with identity, let $A$ be a commutative $k$-algebra with unital structure map $\eta:k\to A$, and let $D$ be a Hasse–Schmidt derivation of $A$ over $k$ of length $m$, where $m$ is a positive integer or $\infty$. For every positive integer $n$ with $n\le m$ and every $c\in k$,

$$D_n(\eta(c))=0.$$

In particular, $D_n(1_A)=0$. When $m=\infty$, this holds at every positive index.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the coefficient maps and the base algebra structure.

## Proof depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for $D_0=\mathrm{id}_A$ and the coefficientwise product identity.
- [Linear map](../../../../../Algebra/modules/linear-map.md), for compatibility with multiplication by a base scalar.

## Proof

Prove $D_n(1_A)=0$ by induction over the allowed positive indices. The product identity at $1_A\cdot1_A$ gives

$$D_n(1_A)=D_n(1_A)+D_n(1_A)+\sum_{i=1}^{n-1}D_i(1_A)D_{n-i}(1_A).$$

The sum is empty for $n=1$ and vanishes by induction for $n>1$. Cancel one copy of $D_n(1_A)$ to obtain $D_n(1_A)=0$. By $k$-linearity, $D_n(\eta(c))=D_n(\eta(c)1_A)=\eta(c)D_n(1_A)=0$.

## Sources

- María de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (2019), Introduction, p. 1, and §1, Definition 1.1 and the discussion immediately following it, p. 2. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209. The source states vanishing at the unit; the scalar assertion follows by $k$-linearity.
