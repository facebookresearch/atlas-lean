# The order built from two polynomials has a regular presentation

The order is automatic: a regular language of convolutions, ordered by the lexicographic order on pairs, is isomorphic to it.

**Lemma.** From polynomials $p, q \in \mathbb{N}[x_1, \ldots, x_k]$ one can construct a regular language $L \subseteq \{0,1\}^+ \otimes \{0,1\}^+$ such that $(L; \le^2_{\mathrm{lex}}) \cong L_{p,q}$, [the order built from them](the-linear-order-built-from-two-polynomials.md). Moreover, if $L_{p,q}$ has a nontrivial automorphism, then there exists a nontrivial automorphism $h$ of $(L; \le^2_{\mathrm{lex}})$ such that $h^{\otimes} = \{x \otimes h(x) \mid x \in L\}$ is regular, that is, such that $h$ is [FA recognizable](automatic-structure.md).

Here $\otimes$ is the convolution of words and $\le^2_{\mathrm{lex}}$ the order of [lexicographic orders on words and on convolutions](lexicographic-orders-on-words-and-convolutions.md), with $\{0,1\}$ ordered by $0 < 1$. The source first builds the same order over an arbitrary alphabet and then codes that alphabet in $\{0,1\}$.

## Depends on

- [The linear order built from two polynomials](the-linear-order-built-from-two-polynomials.md)
- [Automatic structure](automatic-structure.md)
- [Lexicographic orders on words and on convolutions](lexicographic-orders-on-words-and-convolutions.md)
- [Scattered, rigid and automatically rigid linear orders](scattered-rigid-and-automatically-rigid-linear-orders.md)

## Proof depends on

None.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", [arXiv:1204.5653v1](https://arxiv.org/abs/1204.5653v1), the only version readable here and the one whose numbering is used; it appeared as *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022), whose text is paywalled and was not checked, so the published numbering may differ: Lemma 2 with its proof, which builds on Lemma 1, the same construction over an arbitrary alphabet.
