# The linear order built from two polynomials

A scattered linear order assembled from two polynomials, one block for each tuple of arguments, whose rigidity records whether the polynomials ever agree.

Write $\omega$ for the order type of the natural numbers, $\omega^*$ for its reverse, and $\delta = \omega \cdot \omega^*$ for the delimiter order the source fixes, an $\omega^*$-sequence of copies of $\omega$.

**Definition.** For polynomials $p, q \in \mathbb{N}[x_1, \ldots, x_k]$ the linear order $L_{p,q}$ is the $(\mathbb{N}^k; \le_{\mathrm{lex}})$-indexed sum

$$L_{p,q} = \sum_{\bar x \in (\mathbb{N}^k; \le_{\mathrm{lex}})} \bigl((p(\bar x) + \delta) \cdot \omega^* + (q(\bar x) + \delta) \cdot \omega\bigr),$$

an $\omega$-sequence of *blocks* $B(m, n) = (m + \delta) \cdot \omega^* + (n + \delta) \cdot \omega$ with $m, n \in \mathbb{N}$.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)

## Proof depends on

None.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022); read in arXiv:1204.5653v1 ([arXiv](https://arxiv.org/abs/1204.5653v1)), whose numbering is used and whose published numbering and text were not checked: Section 3.2, where $L_{p,q}$ and its blocks are defined, and Section 2, where $\delta = \omega \cdot \omega^*$ is fixed.
