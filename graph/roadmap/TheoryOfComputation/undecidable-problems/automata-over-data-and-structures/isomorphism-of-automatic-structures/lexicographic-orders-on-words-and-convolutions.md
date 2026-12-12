# Lexicographic orders on words and on convolutions

Two orders on words: the lexicographic one, and the order on convolutions of pairs that orders by the first component first.

**Definition.** Let $(\Sigma; \le)$ be a finite linearly ordered alphabet and $u, v \in \Sigma^*$. Then $u \le_{\mathrm{lex}} v$ if $u$ is a prefix of $v$, or $u = xay$ and $v = xbz$ for some word $x$, letters $a < b$ and words $y, z$. For convolutions of pairs of words, $u \otimes v \le^2_{\mathrm{lex}} u' \otimes v'$ if $u <_{\mathrm{lex}} u'$, or $u = u'$ and $v \le_{\mathrm{lex}} v'$.

So $\le^2_{\mathrm{lex}}$ orders a pair by its first component and breaks ties by the second, which is not the lexicographic order on the convolution read as a single word.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)

## Proof depends on

None.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022); read in arXiv:1204.5653v1 ([arXiv](https://arxiv.org/abs/1204.5653v1)), whose numbering is used and whose published numbering and text were not checked: Section 2.2, where both orders are defined.
