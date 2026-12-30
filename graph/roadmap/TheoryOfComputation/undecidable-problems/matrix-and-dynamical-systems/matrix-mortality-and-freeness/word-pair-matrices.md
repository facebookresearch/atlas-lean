# A faithful 3 × 3 matrix representation of word pairs

Choffrut and Karhumäki give a faithful representation of a product of two free monoids by
$3\times 3$ matrices with nonnegative integer entries. For pairs of words over a finite
alphabet $\Sigma$, this means there is an injective map

$$
T:\Sigma^*\times\Sigma^*\longrightarrow \mathbb N^{3\times 3}
$$

such that $T(u,v)T(x,y)=T(ux,vy)$ for all words $u,v,x,y$, including the empty word.
Here juxtaposition of words denotes concatenation and $\mathbb N$ includes zero.

## Depends on

- [Dominoes as ordered pairs of words](../../post-correspondence-problem/domino.md)

## Proof depends on

None.

## Expansion

For a coding of the letters by distinct nonzero digits in an integer base $b\ge 2$, the missing results
are injectivity of the value $c$ (first letter least significant) and the identity
$c(ux)=c(u)+b^{|u|}c(x)$ for all words $u,x$, where $|u|$ is the length of $u$.

## Sources

- C. Choffrut and J. Karhumäki, "Some decision problems on integer matrices", *RAIRO – Theoretical Informatics and Applications* 39(1):125–131, 2005, doi:10.1051/ita:2005007: Section 1 (undecidability of mortality in dimension 3, citing Paterson) and Section 2 (the faithful representation of a product of two free monoids in $3 \times 3$ matrices). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2005007.pdf (the published version).
