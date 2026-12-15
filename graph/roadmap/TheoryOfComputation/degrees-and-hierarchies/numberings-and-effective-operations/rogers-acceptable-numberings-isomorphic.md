# Rogers isomorphism theorem for acceptable numberings

Any two acceptable numberings of the partial computable functions differ only by a computable permutation of indices.

**Theorem (Rogers, 1958).** A numbering $(\psi_e)_{e \in \mathbb{N}}$ of the partial computable functions $\mathbb{N} \rightharpoonup \mathbb{N}$ is *acceptable* if its universal function $(e, n) \mapsto \psi_e(n)$ is partial computable and there are total computable translations to and from a standard numbering $(\varphi_e)$, that is, total computable $s, t$ with $\psi_{s(e)} = \varphi_e$ and $\varphi_{t(e)} = \psi_e$ for all $e$. If $\psi$ and $\theta$ are acceptable numberings, then there is a computable permutation $\pi$ of $\mathbb{N}$ with $\theta_{\pi(e)} = \psi_e$ for every $e$.

## Expansion

Acceptable numberings have computable padding functions: an injective total computable $p(e, k)$ with $\psi_{p(e,k)} = \psi_e$ and $p(e,k) \ne p(e,k')$ for $k \ne k'$, obtained from the s-m-n property. Composing translations with padding gives one-one computable reductions in both directions between the two numberings, and Myhill's back-and-forth argument turns a pair of computable injections into a computable bijection preserving the indexed functions.

Key unstated prerequisites needed before this node is ready for formalization:

- The s-m-n property and padding functions for acceptable numberings
- One-one translations between numberings
- Myhill's back-and-forth construction of a computable isomorphism

## Depends on

- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Recursively isomorphic predicates](../recursive-isomorphism-and-1-equivalence/recursive-isomorphic.md)
- [Myhill's isomorphism theorem, hard direction](../myhill-back-and-forth.md)

## Proof depends on

- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Recursively isomorphic predicates](../recursive-isomorphism-and-1-equivalence/recursive-isomorphic.md)
- [Myhill's isomorphism theorem, hard direction](../myhill-back-and-forth.md)

## Sources

- H. Rogers Jr., "Gödel numberings of partial recursive functions", *Journal of Symbolic Logic* 23 (1958), 331–341, [https://doi.org/10.2307/2964292](https://doi.org/10.2307/2964292) (the isomorphism theorem).
