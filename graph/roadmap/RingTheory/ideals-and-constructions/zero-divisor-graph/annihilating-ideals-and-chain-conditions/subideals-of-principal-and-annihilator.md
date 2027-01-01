# Nonzero subideals of a principal ideal and its annihilator are vertices

Let $R$ be a commutative ring with identity $1\ne 0$, and let $x\in R$ be a nonzero zero divisor. Write $Rx=\{rx:r\in R\}$ for its principal ideal and $P=\operatorname{Ann}_R(x)=\{r\in R:rx=0\}$ for its annihilator. Every nonzero ideal $I$ of $R$ with $I\subseteq Rx$ or $I\subseteq P$ is a vertex of the annihilating-ideal graph $\mathbb{AG}(R)$.

## Depends on

- [Nonzero zero divisors](../vertex.md)
- [The graph of ideals with nonzero annihilator](ideal-vertices.md)

## Proof depends on

- [Nonzero zero divisors](../vertex.md) — supplies a nonzero annihilator of $x$.
- [The graph of ideals with nonzero annihilator](ideal-vertices.md) — gives the vertex criterion for the entire ideal.

## Proof

If $I\subseteq Rx$, choose a nonzero $y\in R$ with $yx=0$. For every $i\in I$ there is an $r\in R$ with $i=rx$, so $yi=r(yx)=0$. If $I\subseteq P$, then $x$ itself annihilates every element of $I$. In each case the same nonzero element annihilates all of $I$, and $I$ is nonzero. The zero ideal is excluded because it is not a vertex.

## Remarks

The cited version is an arXiv preprint. The proof of Theorem 1.1 states the inclusion for annihilating ideals, which includes the zero ideal; the vertex statement removes it.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2) (2011), §0, p. 2, for the vertex definition; §1, proof of Theorem 1.1, p. 3, for the inclusion of both families of subideals.
