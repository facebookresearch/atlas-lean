# Units of a conjugation-stable finite-index subring when $L$ is totally imaginary and quadratic over a totally real field $K$

Let $K$ be a [totally real](../../number-fields-embeddings/totally-real-fields/reality-at-every-embedding.md) number field and let $L$ be a quadratic extension of $K$ that is totally imaginary, with no real embedding into $\mathbb C$. Write $x\mapsto\bar x$ for complex conjugation on $L$, the automorphism of $L$ over $K$ of order $2$, and let $\mathcal O$ be a subring of finite index in the [ring of integers](../../number-fields-embeddings/ring-of-integers.md) $\mathcal O_L$ with $\bar x\in\mathcal O$ for every $x\in\mathcal O$. Then for every unit $u$ of $\mathcal O$ there is a root of unity $\zeta\in\mathcal O$ with $\bar u=\zeta u$. Consequently, writing $\mu(\mathcal O)$ for the roots of unity in $\mathcal O$ and $\mathcal O_{\mathrm{tr}}=\mathcal O\cap K$, the subgroup $\mu(\mathcal O)\cdot\mathcal O_{\mathrm{tr}}^\times$ has index at most $2$ in $\mathcal O^\times$.

## Expansion

A good expansion links a page for the fact that complex conjugation on such an $L$ is compatible with every embedding, $\sigma(\bar x)=\overline{\sigma(x)}$ for every embedding $\sigma\colon L\to\mathbb C$ and every $x\in L$; Mathlib states it for CM fields as `NumberField.IsCMField.complexEmbedding_complexConj`.

## Depends on

- [Reality at every embedding](../../number-fields-embeddings/totally-real-fields/reality-at-every-embedding.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../number-fields-embeddings/ring-of-integers.md)

## Proof depends on

- [Kronecker's theorem: nonzero algebraic integers with all conjugates in the closed unit disc are roots of unity](../../number-fields-embeddings/algebraic-integers-in-the-closed-unit-disc-are-roots-of-unity.md)

## Sources

- Caleb Springer, *Definability and decidability for rings of integers in totally imaginary fields*, Bull. Lond. Math. Soc. 56 (2024), no. 1, 306–318, doi:[10.1112/blms.12933](https://doi.org/10.1112/blms.12933) (not read; unverified); read in [arXiv:2207.00140v3](https://arxiv.org/abs/2207.00140v3) (CC BY 4.0), whose numbering and pages are used: Theorem 2.5 and its proof (Section 2.2, pp. 5–6).
