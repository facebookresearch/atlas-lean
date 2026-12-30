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
- [Free monoid of finite words](../../../../GroupTheory/semigroups-and-monoids/free-monoids-and-words/free-monoid-of-finite-words.md)

## Proof depends on

- [Value of a concatenation of digit lists](../../../../NumberTheory/digits-numeration/digit-properties/base-expansions-of-natural-numbers/value-of-concatenated-digit-lists.md): for multiplicativity.
- [Recovering a digit list from its value](../../../../NumberTheory/digits-numeration/digit-properties/base-expansions-of-natural-numbers/recovering-a-digit-list-from-its-value.md): for injectivity, with the letters coded by distinct nonzero digits.

## Sources

- C. Choffrut and J. Karhumäki, "Some decision problems on integer matrices", *RAIRO – Theoretical Informatics and Applications* 39(1):125–131, 2005, doi:10.1051/ita:2005007: Section 1 (undecidability of mortality in dimension 3, citing Paterson) and Section 2 (the faithful representation of a product of two free monoids in $3 \times 3$ matrices). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2005007.pdf (the published version).
