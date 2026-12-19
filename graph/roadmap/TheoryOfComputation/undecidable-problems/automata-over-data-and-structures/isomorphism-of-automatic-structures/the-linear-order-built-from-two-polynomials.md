# The linear order built from two polynomials

A scattered linear order assembled from two polynomials, one block for each tuple of arguments, whose rigidity records whether the polynomials ever agree.

For a linear order $(I; \le)$ and linear orders $L_i$ indexed by $I$, the sum $\sum_{i \in (I; \le)} L_i$ is the order on the disjoint union of the $L_i$ that keeps each $L_i$ and puts $L_i$ before $L_j$ whenever $i < j$; $L_1 + L_2$ is the case of a two-element index, and $L \cdot I$ is the sum with $L_i = L$ for every $i$, that is, $I$ with each element replaced by a copy of $L$. A natural number $m$ is read as the linear order with $m$ elements. Write $\omega$ for the order type of the natural numbers, $\omega^*$ for its reverse, and $\delta = \omega \cdot \omega^*$ for the delimiter order the source fixes, an $\omega^*$-sequence of copies of $\omega$.

**Definition.** For polynomials $p, q \in \mathbb{N}[x_1, \ldots, x_k]$ the linear order $L_{p,q}$ is the $(\mathbb{N}^k; \le_{\mathrm{lex}})$-indexed sum

$$L_{p,q} = \sum_{\bar x \in (\mathbb{N}^k; \le_{\mathrm{lex}})} \bigl((p(\bar x) + \delta) \cdot \omega^* + (q(\bar x) + \delta) \cdot \omega\bigr),$$

an $(\mathbb{N}^k; \le_{\mathrm{lex}})$-indexed sequence of *blocks* $B(p(\bar x), q(\bar x))$, where $B(m, n) = (m + \delta) \cdot \omega^* + (n + \delta) \cdot \omega$ for $m, n \in \mathbb{N}$.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)
- [Lexicographic orders on words and on convolutions](lexicographic-orders-on-words-and-convolutions.md)

## Proof depends on

None.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", in *Computer Science Logic (CSL 2012)*, LIPIcs vol. 16, pp. 455–469, Schloss Dagstuhl, 2012, doi:[10.4230/LIPIcs.CSL.2012.455](https://doi.org/10.4230/LIPIcs.CSL.2012.455); the refereed conference version, read in the open copy on DROPS, whose numbering is used. It also appeared as *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022), whose text is paywalled and was not checked: Section 3.2, where $L_{p,q}$ and its blocks are defined, and Section 2.2, where the indexed sum, $L \cdot I$ and $\delta = \omega \cdot \omega^*$ are fixed.
