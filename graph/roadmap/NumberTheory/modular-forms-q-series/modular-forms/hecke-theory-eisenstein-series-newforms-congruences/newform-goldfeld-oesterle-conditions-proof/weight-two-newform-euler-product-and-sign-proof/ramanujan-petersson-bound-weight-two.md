# Ramanujan–Petersson bound for weight-two newforms

Let $f = \sum_{n \ge 1} a_n q^n$ be a [normalized newform](../../oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../../hecke-operators-on-q-expansions/hecke-operators/hecke-operator.md) $T_p$ for $p \nmid N$, with $a_1 = 1$. Then $|a_p| \le 2\sqrt p$ for every prime $p \nmid N$.

## Depends on

- [Is Gamma0 Newform](../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator](../../hecke-operators-on-q-expansions/hecke-operators/hecke-operator.md), for the eigenform condition

## Proof depends on

- [Ramanujan bound for the Hecke eigenvalues of weight two](../../hecke-eigenvalues-of-weight-two-normalized-eigen/ramanujan-bound-for-weight-two-hecke-eigenvalues.md), for $|\lambda| \le 2\sqrt p$ for every eigenvalue $\lambda$ of $T_p$ on $S_2(\Gamma_0(N))$, $p \nmid N$

A normalized newform $f$ has $a_1 = 1$, so $f \ne 0$, and $T_p f = a_p f$ for every prime $p \nmid N$. Hence $a_p$ is an eigenvalue of $T_p$ on $S_2(\Gamma_0(N))$, and the bound for these eigenvalues gives $|a_p| \le 2\sqrt p$. Oesterlé fixes this normalization in §2.1 (p. 312) and records the bound just after the Euler product (2.1.1) (p. 313).

## Remarks

For an eigenform whose Fourier coefficients $a_p$ at the good primes are the Frobenius traces of a Weierstrass model over
$\mathbb{Z}$ whose bad primes divide $N$, as for the newform of an elliptic curve over $\mathbb{Q}$, the bound is Hasse's inequality
$|p + 1 - \#E(\mathbb{F}_p)| \le 2\sqrt p$ (Darmon, §1.3, p. 6), the
[Hasse bound](../../../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-bound/hasse-bound.md).

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101, American Mathematical Society (2004), §1.3, p. 6, and §2.5, p. 19.
- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
