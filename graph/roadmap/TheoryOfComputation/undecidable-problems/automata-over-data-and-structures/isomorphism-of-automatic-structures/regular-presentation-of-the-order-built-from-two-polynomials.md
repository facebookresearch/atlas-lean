# The order built from two polynomials has a regular presentation

The order is automatic: a regular language of convolutions, ordered by the lexicographic order on pairs, is isomorphic to it.

**Lemma.** From polynomials $p, q \in \mathbb{N}[x_1, \ldots, x_k]$ one can construct a regular language $L \subseteq \{0,1\}^+ \otimes \{0,1\}^+$ such that $(L; \le^2_{\mathrm{lex}}) \cong L_{p,q}$, [the order built from them](the-linear-order-built-from-two-polynomials.md). Moreover, if $L_{p,q}$ has a nontrivial automorphism, then there exists a nontrivial automorphism $h$ of $(L; \le^2_{\mathrm{lex}})$ such that $h^{\otimes}$ is regular.

Here $\otimes$ is the convolution of words and $\le^2_{\mathrm{lex}}$ the order the source puts on such pairs. The source first builds the same order over an arbitrary alphabet and then codes that alphabet in $\{0,1\}$.

## Depends on

- [The linear order built from two polynomials](the-linear-order-built-from-two-polynomials.md)
- [Automatic structure](automatic-structure.md)
- [Lexicographic orders on words and on convolutions](lexicographic-orders-on-words-and-convolutions.md)
- [Scattered, rigid and automatically rigid linear orders](scattered-rigid-and-automatically-rigid-linear-orders.md)

## Proof depends on

None.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022); read in arXiv:1204.5653v1 ([arXiv](https://arxiv.org/abs/1204.5653v1)), whose numbering is used and whose published numbering and text were not checked: Lemma 2 with its proof, which builds on Lemma 1, the same construction over an arbitrary alphabet.
