# Existence of resolution counterparts for strongly finite logics

Every strongly finite propositional logic $\mathcal{L}$ over a finite signature $\Sigma$ admits an effectively constructible resolution counterpart $\mathrm{Rs} = (\mathcal{A}, \mathcal{F})$ with a finite algebra of verifiers $\mathcal{A}$.

Let $\mathcal{L}$ be determined by a finite family $\mathfrak{M} = \{(A_1, D_1), \dots, (A_k, D_k)\}$ of finite logical matrices over $\Sigma$ ($k \ge 1$). Then there exist a finite $\Sigma$-algebra $\mathcal{A}$ (constructed from the direct product of the matrix algebras $A_1 \times \dots \times A_k$, or a reduced quotient thereof) and an upward-closed family $\mathcal{F} \subseteq \mathcal{P}(|\mathcal{A}|)$ such that for every finite set of formulas $X$ and formula $\varphi$:

$$X \vdash_{\mathcal{L}} \varphi \iff \text{the verifier encoding of } (X, \varphi) \text{ is refutable in } (\mathcal{A}, \mathcal{F}).$$

Consequently, consequence checking for every strongly finite logic reduces uniformly to algebraic resolution refutation, and any proof-search strategy that preserves refutational completeness on finite verifier sets (such as ordered or semantic polarity restrictions) yields a decision procedure for $\mathcal{L}$.

## Depends on

- [Strongly finite logics and logical matrices](strongly-finite-logics-and-logical-matrices.md)
- [Resolution counterparts of finite logics](resolution-counterparts-of-finite-logics.md)

## Proof depends on

- [Strongly finite logics and logical matrices](strongly-finite-logics-and-logical-matrices.md)
- [Resolution counterparts of finite logics](resolution-counterparts-of-finite-logics.md)

## Sources

- Z. Stachniak, *Resolution Proof Systems: An Algebraic Theory*, Kluwer Academic Publishers, 1996, [DOI 10.1007/978-94-015-8622-1](https://doi.org/10.1007/978-94-015-8622-1), Chapter 3, Main Representation Theorem.
