# Kolyvagin's rank-one theorem for curves without complex multiplication

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$
[without complex multiplication](../../../AlgebraicGeometry/elliptic-curves/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md),
let $K$ be an imaginary quadratic field of discriminant $D_K \ne -3, -4$ in which every prime factor of $N$ splits, and
let $y_K \in E(K)$ be [the Heegner point](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md) for a modular
parametrization of $E$. Assume that $y_K$ has infinite order in $E(K)$. Then the
[Mordell–Weil rank](../mordell-weil-rank-of-an-elliptic-curve.md) $\operatorname{rk} E(K)$ is $1$, so that $y_K$ generates a
subgroup of finite index in $E(K)$.

## Expansion

This node is still to be broken down. Its missing prerequisite is Serre's theorem that the mod-$p$ Galois
representation of $E$ is surjective for all but finitely many primes $p$ (Darmon, Theorem 10.4, p. 113; Darmon
attributes this to Serre). Pull request #26741 proposes it as "Serre's open-image theorem", at
`NumberTheory/arithmetic-geometry/galois-images-and-isogenies-of-elliptic-curves/adelic-galois-representations/serre-open-image-theorem.md`,
whose item 2 is that surjectivity; it is to be linked here once that page is on the main branch. With it, a good
expansion applies [Kolyvagin's theorem modulo $p$](kolyvagin-s-theorem-modulo-p.md) to a single prime $p$ that meets its
hypotheses, and passes from the Selmer group to $E(K)$ through the Selmer exact sequence (Darmon, Remarks 10.3 and 10.5).

## Depends on

- [Elliptic curve with complex multiplication](../../../AlgebraicGeometry/elliptic-curves/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md), for curves without complex multiplication
- [The Heegner point of an elliptic curve over an imaginary quadratic field](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md), for $y_K$
- [Mordell–Weil rank of an elliptic curve](../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(K)$

## Proof depends on

- [Kolyvagin's theorem modulo $p$](kolyvagin-s-theorem-modulo-p.md), for the cyclicity of the $p$-Selmer group at a prime $p$ that meets its hypotheses
- [The Selmer exact sequence](../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/selmer-exact-sequence.md), for the passage from the $p$-Selmer group to $E(K)/pE(K)$
- [No rational $p$-torsion under surjective mod-$p$ Galois image](../../../AlgebraicGeometry/elliptic-curves/galois-action-on-torsion-points/no-p-torsion-under-surjective-galois-image.md), for $E(K)[p] = 0$
- [Mordell Weil](../../../AlgebraicGeometry/not-yet-classified/mordell-weil.md), for the finite generation of $E(K)$, by which only finitely many primes $p$ have $y_K \in pE(K)$

The rest of its proof is that of the sources below, as the Expansion describes.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Remark 10.3, p. 113 ("Theorem 10.2 does not imply the full strength of Theorem 10.1,
  because of the restrictions that are made on $p$. However, if $E$ has no complex multiplications, these restrictions
  exclude only finitely many primes $p$, by the following theorem of Serre [Se72]."); Theorem 10.4, p. 113 ("Let $E$
  be an elliptic curve defined over a number field $F$. Assume that $E$ has no complex multiplication, i.e., that
  $\operatorname{End}_{\bar F}(E) = \mathbb{Z}$. Then the natural homomorphism from $G_F$ to $\operatorname{Aut}(E_p)$ is
  surjective, for all but finitely many primes $p$."); Remark 10.5, pp. 113–114 ("Note that Theorem 10.2, applied to a
  single prime $p$ which does not divide $P_K$ and satisfies conditions (1), (2) and (3) above, yields the most
  interesting consequence of Kolyvagin's theorem: for instance it is enough to prove part (1) of Theorem 10.1.").
  Darmon attributes Theorem 10.4 to J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes
  elliptiques*, Invent. Math. 15 (1972), 259–331 (his [Se72]), which is not read here.
