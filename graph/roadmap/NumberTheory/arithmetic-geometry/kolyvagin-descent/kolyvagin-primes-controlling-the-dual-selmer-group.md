# Kolyvagin primes controlling the dual Selmer group

Let $E/\mathbb Q$ be an elliptic curve of conductor $N$ and let $K$ be imaginary quadratic of discriminant $D_K\notin\{-3,-4\}$, with every prime dividing $N$ split in $K$. Assume the sign of $L(E/K,s)$ is $-1$. Take a prime $p\nmid 6ND_K$ with surjective Galois representation on $E[p]$ and $E(K_v)/pE(K_v)=0$ at every $v\mid N$.

Call a rational prime $\ell$ a Kolyvagin prime here if it is inert in $K$, does not divide $2ND_Kp$, and satisfies $p\mid a_\ell$, $p^2\nmid a_\ell$ and $p^2\mid\ell+1$, with $a_\ell$ the coefficient of the newform of $E$. Write $K_\ell$ for the completion at the unique place over $\ell$.

Let $\operatorname{Sel}_p^*(E/K)$ denote the subgroup of $H^1(K,E[p])$ given by the local annihilators of the Kummer images under local Tate duality, using the Weil pairing. A finite set $S$ of Kolyvagin primes controls this group if the map from it to $\bigoplus_{\ell\in S}H^1(K_\ell,E[p])$ given by localization is injective.

There are infinitely many such primes, and some finite set of them controls $\operatorname{Sel}_p^*(E/K)$.

## Depends on

- [The mod-$p$ Galois representation](../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md), for the action on $E[p]$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the coefficients $a_\ell$ and the sign over $\mathbb Q$
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md), for the $p$-Selmer conditions
- [Kummer Map](../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-kummer-map-of-an-elliptic-curve/kummer-map.md), for the local Kummer maps
- [Local Tate duality](../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-fields/local-tate-duality.md), for the duality of $H^1(K_\lambda, E_p)$ with itself through the Weil pairing

## Proof depends on

- [Chebotarev density theorem](../../algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md), for the Kolyvagin primes
- [Unramified classes under local duality](../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-fields/unramified-classes-under-local-duality.md), for the orthogonality of the unramified subgroups

## Expansion

- Translate the conditions on $a_\ell$ and $\ell+1$ into conditions on Frobenius on $E[p^2]$ together with the nontrivial restriction to $K$.
- Pass from $K(E[p^2])$ to the extension cut out by the dual Selmer classes and use Chebotarev to detect them by a finite set of localizations.

## Sources

- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=123), CBMS 101 (2004), author's pagination, Chapter 10, p. 113, conditions (1)–(3) before Theorem 10.2, and §10.2, p. 118, paragraph before Definition 10.17, for the descent hypotheses.
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=125), CBMS 101 (2004), author's pagination, §10.1, Definition 10.10, p. 115, and the paragraph after (10.1), p. 116, for duality and control; §10.2, p. 117, for the Weil pairing identification.
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=128), CBMS 101 (2004), author's pagination, §10.2, Definition 10.17 and Proposition 10.18, pp. 118–119, for the prime conditions, infinitude and control.
