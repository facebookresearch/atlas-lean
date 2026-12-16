# Ramanujan–Petersson bound for weight-two newforms

Let $f = \sum_{n \ge 1} a_n q^n$ be a [normalized newform](../../oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../../hecke-operators/hecke-operator.md) $T_p$ for $p \nmid N$, with $a_1 = 1$. Then $|a_p| \le 2\sqrt p$ for every prime $p \nmid N$.

## Expansion

This node is still to be broken down. A good expansion
states and links, each with a source that proves it, Deligne's theorem in weight $2$, that is,

- the Eichler–Shimura congruence $T_p = F + F^t$ on the reduction of $X_0(N)$ at a prime $p \nmid N$ (Darmon, §2.5, p. 19),
  which identifies $a_p$ with the trace of Frobenius on the reduction modulo $p$ of the Jacobian of $X_0(N)$;
- Weil's Riemann hypothesis for curves over finite fields, which bounds that trace by $2\sqrt p$.

For an eigenform whose Fourier coefficients $a_p$ at the good primes are the Frobenius traces of a Weierstrass model over
$\mathbb{Z}$ whose bad primes divide $N$, as for the newform of an elliptic curve over $\mathbb{Q}$, the bound is Hasse's inequality
$|p + 1 - \#E(\mathbb{F}_p)| \le 2\sqrt p$ (Darmon, §1.3, p. 6), the
[Hasse bound](../../../../../AlgebraicGeometry/elliptic-curves/over-finite-fields/hasse-bound/hasse-bound.md).

## Depends on

- [Is Gamma0 Newform](../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator](../../hecke-operators/hecke-operator.md), for the eigenform condition

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101, American Mathematical Society (2004), §1.3, p. 6, and §2.5, p. 19.
- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
