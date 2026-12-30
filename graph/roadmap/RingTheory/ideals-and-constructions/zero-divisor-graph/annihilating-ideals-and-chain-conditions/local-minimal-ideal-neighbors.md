# A minimal ideal in a local ring is adjacent to every other vertex

Let $R$ be a commutative local ring with identity and nonzero maximal ideal $\mathfrak m$. Let $L$ be a minimal nonzero ideal of $R$, meaning that it contains no strictly smaller nonzero ideal of $R$. Then $\operatorname{Ann}_R(L)=\mathfrak m$, where $\operatorname{Ann}_R(L)$ is the ideal of elements of $R$ that kill every element of $L$. In particular, $L$ is a vertex of the annihilating-ideal graph $\mathbb{AG}(R)$, adjacent to every vertex distinct from $L$.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md)

## Proof

Choose $x_0\in L$ with $x_0\ne 0$. Minimality gives $Rx_0=L$, so the map $R\to L$ given by $r\mapsto rx_0$ is surjective and has kernel $\operatorname{Ann}_R(L)$. Its quotient is isomorphic as an $R$-module to $L$, which is simple by minimality. Thus the kernel is maximal, and it must be $\mathfrak m$ because $R$ is local. Since $\mathfrak m\ne 0$, this proves that $L$ is a vertex. Any other vertex $K$ is a proper ideal and hence lies in $\mathfrak m$, so $KL=0$ and $K$ is adjacent to $L$.

## Remarks

The cited text is the arXiv preprint.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (2011), §1, Theorem 1.4, proof of $(3)\Rightarrow(1)$, Case 1, p. 5; §2, Corollary 2.4, reverse implication, pp. 10–11.
