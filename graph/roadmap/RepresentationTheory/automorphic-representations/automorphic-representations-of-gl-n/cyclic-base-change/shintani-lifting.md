# Shintani's local lifting condition

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, of degree
$\ell$ with Galois generator $\sigma$. Put $G=\mathrm{GL}_n$ for $n\ge 1$. Let $\pi$ and $\Pi$ be
irreducible admissible representations of $G(F)$ and $G(E)$ respectively, with
$\Pi\simeq\Pi\circ\sigma$. For $g\in G(E)$, let $\mathcal N g$ be the $G(F)$-conjugacy class of a
matrix conjugate over $E$ to $g\sigma(g)\cdots\sigma^{\ell-1}(g)$.

Use the [Langlands quotient convention](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/langlands-classification-for-gl-n.md),
item 3: $\Pi=L(\delta_1,\ldots,\delta_r)$ denotes the unique irreducible **quotient** of the
normalized parabolic induction $\delta_1\times\cdots\times\delta_r$. The essentially square-integrable
blocks are in nonincreasing order of their real exponents $e_i$, where
$\delta_i=|\det|_E^{e_i}\delta_i^u$ with $\delta_i^u$ square-integrable.

This notation specifies the representation, not a choice of intertwiner. Let $I_\sigma$ be the action
of $\sigma$ in the canonical extension of $\Pi$ to $G(E)\rtimes\langle\sigma\rangle$ of Arthur–Clozel,
Chapter 1, §2.1. Thus $I_\sigma\Pi(g)=\Pi(\sigma(g))I_\sigma$. For generic $\Pi$ the normalization is
$\lambda\circ I_\sigma=\lambda$ for a nonzero Whittaker functional $\lambda$, using a nontrivial
additive character of $F$ composed with $\operatorname{Tr}_{E/F}$.

**Definition.** $\Pi$ lifts $\pi$ if for every $g$ with $\mathcal N g$ regular semisimple,

$$
\Theta_{\Pi,\sigma}(g)=\Theta_\pi(\mathcal N g).
$$

These are character values: $\Theta_\pi$ is the ordinary character and $\Theta_{\Pi,\sigma}$
represents the distribution $\phi\mapsto\operatorname{tr}(\Pi(\phi)I_\sigma)$ on smooth compactly
supported test functions $\phi$ on $G(E)$.

## Expansion

Separate the canonical extension from the character identity. Include compatibility of the
Whittaker normalization with induction (Lemma 2.1) and the regularity of the twisted character
(Proposition 2.2).

## Depends on

- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)
- [Whittaker models and the Gelfand–Kazhdan theorems for GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/whittaker-models-for-gl-n.md), for the normalizing functional
- [Langlands classification for GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/langlands-classification-for-gl-n.md), item 3 for the quotient notation and the order of the exponents
- [The twisted trace formula and the fundamental lemma for cyclic base change of GLₙ](../twisted-trace-formula-and-fundamental-lemma-for-base-change.md), for the norm on twisted conjugacy classes
- [Hecke-algebra corners of smooth representations and independence of their characters](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for the integrated action of test functions

## Proof depends on

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, Lemma 1.1, p. 3, end of §1,
  p. 9, §2.1, p. 10 (Whittaker normalization), p. 11 (canonical extension and Proposition 2.2),
  and §6.1, Definition 6.1, p. 51. The quotient notation is that of item 3 of the linked Langlands
  classification, not a construction of the intertwiner on a quotient attributed to the book.
