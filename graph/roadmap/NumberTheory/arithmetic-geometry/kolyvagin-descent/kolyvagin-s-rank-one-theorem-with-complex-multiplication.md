# Kolyvagin's rank-one theorem for curves with complex multiplication

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$
[with complex multiplication](../../../AlgebraicGeometry/elliptic-curves/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md),
let $K$ be an imaginary quadratic field of discriminant $D_K \ne -3, -4$ in which every prime factor of $N$ splits, and
let $y_K \in E(K)$ be [the Heegner point](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md) for a modular
parametrization of $E$. Assume that $y_K$ has infinite order in $E(K)$. Then the
[Mordell–Weil rank](../mordell-weil-rank-of-an-elliptic-curve.md) $\operatorname{rk} E(K)$ is $1$.

## Expansion

This node is still to be broken down. For $E$ with complex multiplication Serre's theorem does not apply, and the
argument at a single prime $p$ does not reach the rank (Darmon, Remark 10.3); Darmon proves only that argument
(Remark 10.5: "This is what will be done in the remainder of Chapter 10"). The statement is part (1) of Kolyvagin's
theorem as Darmon states it (Theorem 10.1), whose proof he cites to Kolyvagin's papers [Kol88] and [Kol89] (p. 122). A
good expansion follows that proof and uses the image of Galois for a curve with complex multiplication, which pull
request #26741 proposes as "Galois image of an elliptic curve with complex multiplication", at
`NumberTheory/arithmetic-geometry/galois-images-and-isogenies-of-elliptic-curves/adelic-galois-representations/cm-elliptic-curve-galois-image.md`,
whose item 3 puts the mod-$\ell$ image in the normalizer of a split or a non-split Cartan subgroup; it is to be linked
here once that page is on the main branch.

## Depends on

- [Elliptic curve with complex multiplication](../../../AlgebraicGeometry/elliptic-curves/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md), for curves with complex multiplication
- [The Heegner point of an elliptic curve over an imaginary quadratic field](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md), for $y_K$
- [Mordell–Weil rank of an elliptic curve](../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(K)$

## Proof depends on

Its proof is that of the sources below, as the Expansion describes.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Theorem 10.1, p. 113 ("If $P_K$ is a point of infinite order, then the following are true.
  (1) The rank of $E(K)$ is equal to 1; (2) The Shafarevich-Tate group of $E$ over $K$ is finite."), stated with no
  condition on complex multiplication, as is Theorem 3.21, p. 40; Remark 10.3, p. 113; Remark 10.5, p. 114; and p. 122
  ("Kolyvagin's theorem is proved in [Kol88] and [Kol89].").
- V. A. Kolyvagin, *Finiteness of $E(\mathbb{Q})$ and $\text{Ш}(E, \mathbb{Q})$ for a subclass of Weil curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. 52 (1988), no. 3, 522–540; and *The Mordell–Weil and Shafarevich–Tate groups for Weil elliptic curves*, Izv.
  Akad. Nauk SSSR Ser. Mat. 52 (1988), no. 6, 1154–1180. Not read here; cited as Darmon cites them (his [Kol88] and
  [Kol89]).
