# The order built from two polynomials is rigid exactly when they never agree

Each block of the order must be mapped onto itself, and a block is rigid exactly when its two parameters differ.

**Theorem.** Let $p, q \in \mathbb{N}[x_1, \ldots, x_k]$ and let $L_{p,q}$ be [the order built from them](the-linear-order-built-from-two-polynomials.md). Every automorphism of $L_{p,q}$ maps every block onto itself, and the block $B(m, n)$ is rigid if and only if $m \ne n$. Hence

$$L_{p,q} \text{ is rigid} \iff p(\bar x) \ne q(\bar x) \text{ for all } \bar x \in \mathbb{N}^k.$$

Moreover $L_{p,q}$ is scattered: it is a sum over the well-order $(\mathbb{N}^k; \le_{\mathrm{lex}})$ of sums over $\omega^*$ and $\omega$ of the scattered orders $m + \delta$, and a scattered-indexed sum of scattered orders is scattered.

## Depends on

- [The linear order built from two polynomials](the-linear-order-built-from-two-polynomials.md)
- [Scattered, rigid and automatically rigid linear orders](scattered-rigid-and-automatically-rigid-linear-orders.md)

## Proof depends on

None.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", [arXiv:1204.5653v1](https://arxiv.org/abs/1204.5653v1), the only version readable here and the one whose numbering is used; it appeared as *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022), whose text is paywalled and was not checked, so the published numbering may differ: Section 3.2, the paragraph after the definition of $L_{p,q}$, with its displayed equivalence (1).
