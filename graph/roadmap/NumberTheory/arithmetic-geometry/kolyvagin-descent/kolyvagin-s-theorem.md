# Kolyvagin's theorem

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$, let $K$ be an
imaginary quadratic field of discriminant $D_K \ne -3, -4$ in which every prime factor of $N$ splits, and let
$y_K \in E(K)$ be [the Heegner point](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md) for a modular parametrization of $E$.
Assume that $y_K$ has infinite order in $E(K)$. Then

1. the Mordell–Weil group $E(K)$ has rank $1$, so that $y_K$ generates a subgroup of finite index;
2. the [Shafarevich–Tate group](../cassels-tate-pairing/elliptic-tate-shafarevich.md) $\text{Ш}(E/K)$ is finite.

Gross also records Kolyvagin's bound on the order of $\text{Ш}(E/K)$ (his Theorem 1.3 (2)); this page does not state
it.

## Depends on

- [The Heegner point of an elliptic curve over an imaginary quadratic field](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md), for $y_K$
- [The Shafarevich–Tate group of an elliptic curve over a number field](../cassels-tate-pairing/elliptic-tate-shafarevich.md), for $\text{Ш}(E/K)$
- [Mordell–Weil rank of an elliptic curve](../mordell-weil-rank-of-an-elliptic-curve.md), for the rank of $E(K)$

## Proof depends on

- [Kolyvagin's rank-one theorem for curves without complex multiplication](kolyvagin-s-rank-one-theorem-without-complex-multiplication.md), for item 1 when $E$ has no complex multiplication
- [Kolyvagin's rank-one theorem for curves with complex multiplication](kolyvagin-s-rank-one-theorem-with-complex-multiplication.md), for item 1 when $E$ has complex multiplication
- [Kolyvagin's finiteness theorem for the Shafarevich–Tate group](finiteness-of-sha-when-the-heegner-point-has-infinite-order.md), for item 2
- [Kolyvagin's theorem modulo $p$](kolyvagin-s-theorem-modulo-p.md), for the cyclicity of the $p$-Selmer group at a prime $p$ that meets its hypotheses
- [The Selmer exact sequence](../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/selmer-exact-sequence.md), for the exact sequence $0 \to E(K)/pE(K) \to S^{(p)}(K, E) \to \text{Ш}(K, E)[p] \to 0$
- [No rational $p$-torsion under surjective mod-$p$ Galois image](../../../AlgebraicGeometry/elliptic-curves/galois-action-on-torsion-points/no-p-torsion-under-surjective-galois-image.md), for $E(K)[p] = 0$

The rest of its proof is that of the sources below.

## Sources

- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989),
  London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256: Theorem 1.3, p. 236 ("Assume that
  the point $y_K$ has infinite order in $E(K)$. Then (1) the group $E(K)$ has rank 1, (2) the group $\text{Ш}(E/K)$ is
  finite, of order dividing $t_{E/K} \cdot (I_K)^2$."), with the setting of §1, p. 235.
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Theorem 3.21, p. 40 ("If $P_K$ is non-torsion, then the following are true: (1) The
  Mordell-Weil group $E(K)$ is of rank one, so that $P_K$ generates a finite-index subgroup of $E(K)$; (2) The
  Shafarevich-Tate group of $E/K$ is finite."); Theorem 10.1, p. 113.
- V. A. Kolyvagin, *Euler systems* (1988), in *The Grothendieck Festschrift*, Progr. Math., Birkhäuser, Boston, 1990,
  Theorem A. Not read here; cited as Gross cites it (p. 236, and his reference [K1]).
