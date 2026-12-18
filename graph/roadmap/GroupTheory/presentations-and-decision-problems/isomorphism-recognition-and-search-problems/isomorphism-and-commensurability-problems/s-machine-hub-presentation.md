# The hub-augmented presentation from start and accept words

Let $\langle X\mid R\rangle$ be a finite group presentation, with generator alphabet $X$ and relator words $R$ in $X$ and its formal inverses. Let $S$ be a finite alphabet, let the start word $W_{\mathrm{st}}$ be a word in $S$ and its formal inverses, and let the accept word $W_{\mathrm{ac}}$ be a word in $X$ and its formal inverses. The remaining input is a positive integer $L$ and an ordered tuple $(\iota_1,\ldots,\iota_L)$ of injections $\iota_i\colon S\to X$ with pairwise disjoint images. For $1\le i\le L$, write $W_{\mathrm{st}}^{(i)}$ for the word obtained by replacing each letter $a^{\varepsilon}$ of $W_{\mathrm{st}}$, with $a\in S$ and $\varepsilon\in\{1,-1\}$, by $\iota_i(a)^{\varepsilon}$. The hub-augmented presentation for these data is the presentation on $X$ obtained by adjoining the relators $W_{\mathrm{st}}^{(1)}\cdots W_{\mathrm{st}}^{(L)}$ and $(W_{\mathrm{ac}})^L$ to $R$.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Algorithmic problems in groups with quadratic Dehn function", Groups, Geometry, and Dynamics 16 (2022), 1289–1339, doi:10.4171/GGD/694, arXiv:2012.10417v1, Section 3.1, equation (3.8).
