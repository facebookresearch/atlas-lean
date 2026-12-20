# An integral of a prescribed Hasse–Schmidt sequence

Let $k$ be a commutative ring and $A$ a commutative $k$-algebra. For a positive integer $r$ or $r=\infty$, write $\operatorname{HS}_k(A;r)$ for the Hasse–Schmidt derivations of $A$ over $k$ of length $r$.

Fix lengths $m\le n$ and a sequence $D\in\operatorname{HS}_k(A;m)$. A sequence $E\in\operatorname{HS}_k(A;n)$ is an **$n$-integral of $D$** precisely when its truncation $\tau_{nm}(E)$ through degree $m$ equals $D$.

**Unfolding the truncation.** The required equalities of $k$-linear maps are

$$
E_i=D_i \qquad \text{for every integer } i \text{ with } 0\le i\le m.
$$

For finite $m$ the last required equality is $E_m=D_m$, including when $m=n$. For $m=\infty$ both sequences are infinite, and the equality is required at every nonnegative integer index.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), for truncation only.
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Proof depends on

None; this is a definition.

## Sources

- María de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse-Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* **224** (2020), 106209. In arXiv:1901.03580v1, §1, p. 2: Definition 1.1, operation 2 (truncation) and the second item of Definition 1.2.
