# Shintani lifting as equality on regular twisted classes

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, of degree
$\ell$ with Galois generator $\sigma$. For $n\ge 1$ put $G=\mathrm{GL}_n$. Let $\pi$ and $\Pi$ be
smooth complex irreducible admissible representations of $G(F)$ and $G(E)$ respectively, with
$\Pi\simeq\Pi\circ\sigma$. Use the [canonical operator](scalar-normalization-and-descent-of-the-cyclic-intertwiner.md)
$I_\sigma$ on $\Pi$, with $I_\sigma\Pi(g)=\Pi(\sigma(g))I_\sigma$.

For $g\in G(E)$ let $\mathcal N g$ be the $G(F)$-conjugacy class of a matrix conjugate over $E$
to $g\sigma(g)\cdots\sigma^{\ell-1}(g)$. Call $g$ *$\sigma$-regular* if this norm is regular
semisimple, that is, its representatives have $n$ distinct eigenvalues over an algebraic closure.

Fix Haar measures on both groups. Write $\Theta_{\Pi,\sigma}$ and $\Theta_\pi$ for the locally
constant representatives on the $\sigma$-regular and regular semisimple loci, respectively, of

$$
\phi\longmapsto\operatorname{tr}(\Pi(\phi)I_\sigma),\qquad
f\longmapsto\operatorname{tr}(\pi(f)).
$$

Here $\Pi(\phi)=\int_{G(E)}\phi(g)\Pi(g)\,dg$ for locally constant compactly supported complex
functions $\phi$, and likewise for $\pi(f)$ on $G(F)$. The traces are finite-rank traces.

**Shintani's lifting condition.** Say that $\Pi$ lifts $\pi$ with respect to $\sigma$ if and only if
for every $\sigma$-regular $g$ and every $h\in\mathcal N g$,

$$
\Theta_{\Pi,\sigma}(g)=\Theta_\pi(h).
$$

**Lemma.** For every $\sigma$-regular $g$, both sides are functions of its $\sigma$-conjugacy
class. For $x\in G(E)$, the element $g'=x^{-1}g\sigma(x)$ is again $\sigma$-regular,
$\mathcal N g'=\mathcal N g$, and
$\Theta_{\Pi,\sigma}(g')=\Theta_{\Pi,\sigma}(g)$. The value of $\Theta_\pi(h)$ is independent of
$h\in\mathcal N g$. Thus one pair of representatives per regular twisted class suffices.

## Depends on

- [Scalar normalization and descent of the cyclic intertwiner](scalar-normalization-and-descent-of-the-cyclic-intertwiner.md)
- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md), for the descended class and twisted conjugacy
- [Twisted characters of GLₙ are locally integrable functions](regularity-of-twisted-characters.md), for the regular representative of the twisted character
- [Harish-Chandra's regularity theorem for characters of p-adic reductive groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/harish-chandra-regularity-theorem-for-characters.md), for the ordinary character
- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for admissibility and finite-rank operators
- [Hecke-algebra corners of smooth representations and independence of their characters](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for the integrated action of test functions
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Modular function of a locally compact group](../../../../MeasureTheory/haar-measure/modular-character.md), for translation of Haar measure on compact open sets
- [Trace of a product in either order](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md), for conjugate maps on finite-dimensional images
- [Linear algebraic groups over local fields and their groups of rational points](../../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for compact open neighbourhoods

## Expansion

Separate the transformation of the integrated operators under twisted conjugation from the
passage to pointwise values on the open regular locus.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, Lemma 1.1, p. 3, end of §1,
  p. 9, §2.1, Proposition 2.2, p. 11, and §6.1, Definition 6.1, p. 51 (not read; unverified).
  The reference is for the norm, character and lifting conventions. Independence of the
  representatives is derived here.
