# Finite neighbor sets give finitely many subideals

Let $R$ be a commutative ring with identity, let $x\in R$, and suppose the principal ideal $I=Rx$ is a vertex of the annihilating-ideal graph $\mathbb{AG}(R)$. Set $J=\operatorname{Ann}_R(I)=\{r\in R:ra=0\text{ for every }a\in I\}$. Then $J$ is also a vertex. If $I$ and $J$ each have finitely many neighbors, then each of the sets $\{K:K\text{ is an ideal of }R,\ K\subseteq I\}$ and $\{K:K\text{ is an ideal of }R,\ K\subseteq J\}$ is finite.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- Monotonicity of ideal multiplication under inclusion: $AC\subseteq BC$ whenever $A\subseteq B$ for ideals $A,B,C$ of $R$.

## Proof

Since $I$ is a vertex, $J\ne 0$. Also $IJ=0$ and $I\ne 0$, so $I$ witnesses that $J$ is a vertex. If $K\subseteq I$ is a nonzero ideal, then $KJ=0$, so $K$ is a vertex and is adjacent to $J$ unless $K=J$. Consequently, the subideals of $I$ are contained in the union of the neighbor set of $J$ and $\{0,J\}$. If $K\subseteq J$ is a nonzero ideal, the same reasoning using $KI=0$ shows that the subideals of $J$ are contained in the union of the neighbor set of $I$ and $\{0,I\}$. Both unions are finite. This argument also covers $I=J$: a vertex is not counted as its own neighbor.

## Remarks

The cited text is the arXiv preprint.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (2011), §1, Theorem 1.4, proof of $(3)\Rightarrow(1)$, p. 5.
