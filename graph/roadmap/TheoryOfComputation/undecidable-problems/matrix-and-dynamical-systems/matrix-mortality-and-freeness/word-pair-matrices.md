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

For binary words the digits $0$ and $1$ also serve (Cassaigne and Nicolas, Lemma 7.20). Let
$\beta:\{0,1\}^*\to\mathbb N$ be given by $\beta(\varepsilon)=0$, $\beta(0)=0$, $\beta(1)=1$ and
$\beta(uv)=\beta(u)+2^{|u|}\beta(v)$, so that a word read from right to left is a binary numeral
of its value, and put

$$
T(u,v)=\begin{pmatrix}2^{|u|}&0&\beta(u)\\0&2^{|v|}&\beta(v)\\0&0&1\end{pmatrix}.
$$

Then $T(u,v)T(x,y)=T(ux,vy)$. The map $\beta$ is not injective, since $\beta(u0)=\beta(u)$, but the
diagonal also records the lengths, and $|u|$ and $\beta(u)$ together determine $u$; so $T$ is
injective. An injective morphism preserves and reflects codes: a set of pairs of words is a
[code](the-freeness-problem-for-semigroups.md) exactly when its image is.

## Sources

- C. Choffrut and J. Karhumäki, "Some decision problems on integer matrices", *RAIRO – Theoretical Informatics and Applications* 39(1):125–131, 2005, doi:10.1051/ita:2005007: Section 1 (undecidability of mortality in dimension 3, citing Paterson) and Section 2 (the faithful representation of a product of two free monoids in $3 \times 3$ matrices). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2005007.pdf (the published version).
- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used: Lemma 7.20 with its proof, for words over $\{0,1\}$, which the source attributes to its references [40], [11] and [22].
