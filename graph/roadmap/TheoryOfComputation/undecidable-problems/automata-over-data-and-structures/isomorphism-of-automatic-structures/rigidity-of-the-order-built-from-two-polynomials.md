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

- D. Kuske, "Isomorphisms of scattered automatic linear orders", in *Computer Science Logic (CSL 2012)*, LIPIcs vol. 16, pp. 455–469, Schloss Dagstuhl, 2012, doi:[10.4230/LIPIcs.CSL.2012.455](https://doi.org/10.4230/LIPIcs.CSL.2012.455); the refereed conference version, read in the open copy on DROPS, whose numbering is used. It also appeared as *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022), whose text is paywalled and was not checked: Section 3.2, the paragraph after the definition of $L_{p,q}$, with its displayed equivalence.
- The same work, read in [arXiv:1204.5653v1](https://arxiv.org/abs/1204.5653v1), whose numbering differs: its Lemma 1 and Lemma 2 are the conference version's Lemma 3 and Lemma 4, its Theorem 2 and Corollary 1 are Theorem 5 and Corollary 6, its Theorem 1 is Corollary 2, and its references [21] and [25] are [22] and [26]: Section 3.2, for the scatteredness of $L_{p,q}$, which the conference version does not spell out.
