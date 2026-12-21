# The first cohomology of an abelian variety over a henselian field and over its completion

Let $R$ be an excellent henselian discrete valuation ring with finite residue field, $K$ its field of fractions, $\hat K$ the
completion of $K$, and $A$ an [abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md)
over $K$. Then the map

$$H^1(K, A) \to H^1(\hat K, A),$$

induced by $K \subseteq \hat K$ on Galois cohomology, is an isomorphism. Here the coefficients are the separable points:
$H^1(K, A) = H^1(\operatorname{Gal}(K^{\mathrm{sep}}/K), A(K^{\mathrm{sep}}))$ for a separable closure $K^{\mathrm{sep}}$ of $K$, and
$H^1(\hat K, A) = H^1(\operatorname{Gal}((\hat K)^{\mathrm{sep}}/\hat K), A((\hat K)^{\mathrm{sep}}))$ for a separable closure
$(\hat K)^{\mathrm{sep}}$ of $\hat K$, with the map given by a $K$-embedding $K^{\mathrm{sep}} \to (\hat K)^{\mathrm{sep}}$.

Milne's proof: the injectivity follows from Greenberg's approximation theorem, because an element of $H^1(K, A)$ is
represented by a torsor $P$ over $K$, which extends to a flat projective scheme $\mathcal{P}$ over $R$; if $P(\hat K)$ is nonempty,
then $\mathcal{P}(R/\mathfrak{m}^i)$ is nonempty for all $i$, which, by Greenberg's theorem, implies that $\mathcal{P}(R)$ is nonempty. For
the surjectivity, endow $H^1(\hat K, A)$ with its natural topology; $H^1(K, A)$ is dense in it, because for any finite Galois
extension $L$ of $K$ the group $Z^1(L/K, A)$ has a natural structure of algebraic group, to which Greenberg's theorem applies
again, and the topology on $H^1(\hat K, A)$ is discrete, by Milne's Proposition I.3.8.

## Expansion

The [general Néron component-group comparison](unramified-neron-component-cohomology.md) gives Proposition I.3.8 for the completed field without a good-reduction hypothesis. [Places of good reduction](places-of-good-reduction.md) records the case in which the component group is trivial.

The remaining steps are:

- State Greenberg's approximation theorem over an excellent henselian discrete valuation ring in the form needed for the point approximation and lifting arguments.
- Establish that a torsor under $A$ over $K$ extends to a flat projective scheme over $R$.
- Construct the algebraic group of cocycles $Z^1(L/K,A)$ for finite Galois extensions $L/K$ and use it with approximation to establish density.
- Define the natural topology on $H^1(\hat K,A)$ and show how the general component-group comparison implies that this topology is discrete.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $K$ and $\hat K$
- [Cohomology of a profinite group with discrete coefficients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for Galois cohomology

## Proof depends on


- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron model in Proposition I.3.8
- [Néron components compute first unramified cohomology](unramified-neron-component-cohomology.md)

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Remark 3.10 (a) (ii) and its proof, pp. 47–48 ("Let $R$ be an excellent Henselian discrete valuation ring with
  finite residue field, and let $K$ be the field of fractions of $R$. … Let $\hat K$ be the completion of $K$. Then … (ii) the map
  $H^1(K, A) \to H^1(\hat K, A)$ is an isomorphism"), and Proposition 3.8, pp. 46–47; Chapter I, §0, "Extensions of
  algebraic groups", p. 11, for the coefficients ("Let $k$ be a field, and let $G = \operatorname{Gal}(k^s/k)$. … we often
  write $H^r(k, A)$ for $H^r(G, A(k^s))$").
- Milne attributes the approximation theorem to M. J. Greenberg, 1966, and the structure of algebraic group on
  $Z^1(L/K, A)$ to J. S. Milne, 1980, p. 115 (ADT pp. 47–48).
