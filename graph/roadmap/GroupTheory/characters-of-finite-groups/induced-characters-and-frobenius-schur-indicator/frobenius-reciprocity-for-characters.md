# Frobenius reciprocity for characters

Let $G$ be a finite group, $H$ a subgroup, $V$ a finite-dimensional complex representation of $G$ and $W$ a finite-dimensional complex representation of $H$. With the inner products $(f_1, f_2)_G = |G|^{-1} \sum_{g \in G} f_1(g) \overline{f_2(g)}$ on class functions of $G$ and $(\ ,\ )_H$ likewise on $H$,

$$
(\chi_{\operatorname{Ind}_H^G W}, \chi_V)_G = (\chi_W, \chi_{\operatorname{Res}_H^G V})_H,
$$

where $\chi_{\operatorname{Res}_H^G V}$ is the restriction of $\chi_V$ to $H$. Both sides equal $\dim \operatorname{Hom}_G(V, \operatorname{Ind}_H^G W) = \dim \operatorname{Hom}_H(\operatorname{Res}_H^G V, W)$.

## Expansion

Statement prerequisites:

- [Coinduced (induced) representation](induced-representation.md), for $\operatorname{Ind}_H^G W$
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), for characters
- [Class functions on a group](../irreducible-characters-and-class-functions/is-class-function.md), for class functions

Proof prerequisites:

- [Frobenius reciprocity: a linear isomorphism between restriction and coinduction hom spaces](frobenius-reciprocity.md), for the equality of the dimensions of the two spaces of intertwiners, through a $k$-linear isomorphism
- [Character values at inverses are complex conjugates](../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-inv-eq-conj.md), to pass from the form with $\chi(g^{-1})$ to the Hermitian inner product
- [The inner product of two characters is the dimension of the intertwiners](character-inner-product-is-the-dimension-of-intertwiners.md), which turns those dimensions into inner products

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Theorem 3.8, p. 37, and Theorem 4.33, p. 56.
- V. Serganova, *Representation theory*, lecture notes, week 4 (September 27, 2005), <https://math.berkeley.edu/~serganov/math252/notes4.pdf>, Theorem 2.4, with the symmetric bilinear form $(f,h)=|G|^{-1}\sum_{s\in G}f(s^{-1})h(s)$ of week 2, <https://math.berkeley.edu/~serganov/math252/notes2.pdf>, p. 2. On characters over $\mathbb{C}$ this is the Hermitian product with its arguments exchanged, using $\chi(s^{-1})=\overline{\chi(s)}$; taking complex conjugates of that identity gives the displayed formula.
