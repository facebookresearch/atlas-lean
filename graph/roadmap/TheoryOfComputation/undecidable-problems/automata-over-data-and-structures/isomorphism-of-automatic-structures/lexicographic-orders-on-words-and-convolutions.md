# Lexicographic orders on words and on convolutions

Two orders on words: the lexicographic one, and the order on convolutions of pairs that orders by the first component first.

**Definition.** Let $(\Sigma; \le)$ be a linearly ordered set and $u, v \in \Sigma^*$. Then $u \le_{\mathrm{lex}} v$ if $u$ is a prefix of $v$, or $u = xay$ and $v = xbz$ for some word $x$, letters $a < b$ and words $y, z$. For [convolutions](automatic-structure.md) of pairs of words, $u \otimes v \le^2_{\mathrm{lex}} u' \otimes v'$ if $u <_{\mathrm{lex}} u'$, or $u = u'$ and $v \le_{\mathrm{lex}} v'$.

So $\le^2_{\mathrm{lex}}$ orders a pair by its first component and breaks ties by the second.

## Depends on

- [Automatic structure](automatic-structure.md)
- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)

## Proof depends on

None.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", [arXiv:1204.5653v1](https://arxiv.org/abs/1204.5653v1), the only version readable here and the one whose numbering is used; it appeared as *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022), whose text is paywalled and was not checked, so the published numbering may differ: Section 2.2, where both orders are defined.
