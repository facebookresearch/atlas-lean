# A period from the difference of local primitives

**Lemma (Berkich, §5, proof of Proposition 5.7(b), pp. 11–12).** Let $M=U\cup V$ be a smooth manifold without boundary covered by two open sets, and let $k\ge 1$ be an integer. Suppose smooth real $(k-1)$-forms $\eta_U$ on $U$ and $\eta_V$ on $V$ have the same exterior derivative on $U\cap V$. Let $\omega$ be the closed $k$-form on $M$ obtained by gluing $d\eta_U$ and $d\eta_V$, and set $\alpha=\eta_U|_{U\cap V}-\eta_V|_{U\cap V}$.

Let $a$ and $b$ be finite real smooth singular $k$-chains in $U$ and $V$, respectively, and suppose their sum $z=a+b$, formed by inclusion into $M$, is a cycle. Write $\partial$ for the smooth singular boundary operator with alternating ordered faces and $\partial_0=0$. Integration on a chain is the $\mathbb R$-linear extension of integration on smooth simplices. Then $c=\partial a=-\partial b$, with the equality taken in $M$, is a real smooth singular $(k-1)$-cycle in $U\cap V$, and

$$
\int_z\omega=\int_c\alpha.
$$

**Proof.** Since $\partial z=0$, the two boundaries cancel as chains in $M$. Each simplex with a nonzero coefficient in $c$ therefore occurs in both boundaries and has image in $U\cap V$. The boundary squares to zero, so $c$ is a cycle, including when $k=1$. Apply Stokes on smooth chains, the cochain-map identity for integration, separately to $a$ and $b$:

$$
\int_z\omega
=\int_a d\eta_U+\int_b d\eta_V
=\int_{\partial a}\eta_U+\int_{\partial b}\eta_V
=\int_c\alpha.
$$

## Depends on

- [Smooth singular chains](../smooth-manifold-singular-models/smooth-singular-chains.md)
- [The real de Rham complex](../real-de-rham-singular-models/real-de-rham-complex.md)
- [Integration on a smooth simplex](../smooth-manifold-singular-models/integrate-smooth-simplex.md)

## Proof depends on

- [The prescribed cochain map](../real-de-rham-singular-models/singular-integration-source.md)

## Sources

- Chad Berkich, [*Homology, Cohomology, and the De Rham Theorem*](https://math.uchicago.edu/~may/REU2021/REUPapers/Berkich.pdf#page=11), 2021, §5, proof of Proposition 5.7(b), pp. 11–12 (the overlap formula); Definition 5.3 and Theorem 5.4, p. 10 (simplex integration and Stokes for chains); §2, Definition 2.5, p. 2, and Proposition 2.6, pp. 2–3 (the boundary convention and its square).
