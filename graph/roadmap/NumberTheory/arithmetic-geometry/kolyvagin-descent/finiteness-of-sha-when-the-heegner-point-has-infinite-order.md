# Kolyvagin's finiteness theorem for the Shafarevich–Tate group

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$, with or without complex multiplication, let $K$ be an
imaginary quadratic field of discriminant $D_K \ne -3, -4$ in which every prime factor of $N$ splits, and let
$y_K \in E(K)$ be [the Heegner point](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md) for a modular
parametrization of $E$. Assume that $y_K$ has infinite order in $E(K)$. Then the
[Shafarevich–Tate group](../cassels-tate-pairing/elliptic-tate-shafarevich.md) $\text{Ш}(E/K)$ is finite.

## Expansion

This node is still to be broken down. A good expansion states and links the following. For the primes $p$ that meet
the hypotheses of [Kolyvagin's theorem modulo $p$](kolyvagin-s-theorem-modulo-p.md), $\text{Ш}(E/K)_p = 0$, so the
$p$-primary part vanishes; at the remaining primes a bound on $\text{Ш}(E/K)_p$ does not bound the $p$-primary part,
which may contain a divisible group, and the statement needs Kolyvagin's refinement: at the primes dividing $y_K$, an
argument with powers $p^n$, using that $p^n$ does not divide $y_K$ for large $n$; at the primes where the Galois group
of $\mathbb{Q}(E_p)$ is smaller, Serre's theorem that the image of $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ in
$\mathrm{GL}_2(\mathbb{Z}/p^n\mathbb{Z})$ has bounded index; the bound on the $p$-primary part of $\text{Ш}(E/K)$ by
Kolyvagin's techniques on ideal class groups (Gross, p. 237); and the prime $p = 2$, which Kolyvagin's theorem modulo
$p$ excludes. For $E$ with complex multiplication, the statement rests on the full theorem (Kolyvagin, Theorem A),
which this page cites for everything Kolyvagin's theorem modulo $p$ does not prove.

## Depends on

- [The Heegner point of an elliptic curve over an imaginary quadratic field](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md), for $y_K$
- [The Shafarevich–Tate group of an elliptic curve over a number field](../cassels-tate-pairing/elliptic-tate-shafarevich.md), for $\text{Ш}(E/K)$

## Proof depends on

- [Kolyvagin's theorem modulo $p$](kolyvagin-s-theorem-modulo-p.md), for the primes $p$ that meet its hypotheses

The rest of its proof is that of the sources below, as the Expansion describes.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Theorem 3.21, p. 40 ("Let $\{P_n\}_n$ be a Heegner system attached to $(E, K)$. If $P_K$ is
  non-torsion, then the following are true: (1) The Mordell-Weil group $E(K)$ is of rank one, so that $P_K$ generates a
  finite-index subgroup of $E(K)$; (2) The Shafarevich-Tate group of $E/K$ is finite."), and Theorem 10.1 (2), p. 113.
- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989),
  London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256: Theorem 1.3 (2), p. 236, and the
  account of Kolyvagin's refinement after Proposition 2.1, p. 237. Not read here; carried over with the text it
  supports.
- V. A. Kolyvagin, *Euler systems* (1988), in *The Grothendieck Festschrift*, Progr. Math., Birkhäuser, Boston, 1990,
  Theorem A. Not read here; cited as Gross cites it (p. 236, and his reference [K1]).
