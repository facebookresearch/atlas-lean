# Hecke relations and Euler product of a weight-two newform on $\Gamma_0(N)$

Let $N \ge 1$ and let $f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i \tau}$, be a [normalized newform](../oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../hecke-operators/hecke-operator.md) $T_p$
for the primes $p \nmid N$, with $a_1 = 1$. Then:

1. $a_{mn} = a_m a_n$ for all coprime positive integers $m$ and $n$;
2. $a_{p^{r+1}} = a_p a_{p^r} - p\, a_{p^{r-1}}$ for every prime $p \nmid N$ and every $r \ge 1$;
3. $a_{p^r} = a_p^r$ for every prime $p \mid N$ and every $r \ge 0$.

Equivalently, the Dirichlet series $L(f, s) = \sum_{n \ge 1} a_n n^{-s}$ has the Euler product

$$L(f, s) = \prod_{p \mid N} (1 - a_p p^{-s})^{-1} \prod_{p \nmid N} (1 - a_p p^{-s} + p^{1 - 2s})^{-1}$$

as an identity of formal Dirichlet series, the products running over the primes $p$: for every $n \ge 1$ the
coefficients of $n^{-s}$ on the two sides are equal.

## Remarks

The source's claims beyond the statement above.

- Oesterlé, §2.1, pp. 312–313, for a normalised newform of weight $2$ and level $N$: "La série de Dirichlet associée $L(f, s) = \sum_{n=1}^{\infty} a_n n^{-s}$ a alors une décomposition en produit eulérien : (2.1.1) $L(f, s) = \prod_{p \mid N} (1 - a_p p^{-s})^{-1} \prod_{p \nmid N} (1 - a_p p^{-s} + p^{1-2s})^{-1}$."

## Depends on

- [Is Gamma0 Newform](../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator](../hecke-operators/hecke-operator.md), for the eigenform condition

## Proof depends on

- [Atkin–Lehner theory of weight-two newforms](../newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md), for $f$ being a normalized eigenform of weight $2$ on $\Gamma_0(N)$ (its claim 1)
- [Is Normalized Eigenform iff hecke T](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the eigenvalue equations $T_p f = a_p f$ ($p \nmid N$) and $U_p f = a_p f$ ($p \mid N$) of a normalized eigenform
- [Hecke T eq smul iff](../normalized-hecke-eigenforms-of-weight-two-on-n/hecke-t-eq-smul-iff.md) and [Hecke U eq smul iff](../normalized-hecke-eigenforms-of-weight-two-on-n/hecke-u-eq-smul-iff.md), for those equations on $q$-coefficients

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1, p. 312 (the definition of a normalised newform: "une newform (au sens de loc. cit.) $f = \sum_{n=1}^{\infty} a_n q^n$ (avec $q = e^{2\pi i\tau}$) de poids 2 pour le groupe $\Gamma_0(N)$, fonction propre des opérateurs de Hecke $T_p$ ($p \nmid N$), dont le premier coefficient $a_1$ est égal à 1") and p. 313 ((2.1.1)), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101, American Mathematical Society, 2004; author's version, <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers printed in that version: (2.8), p. 15 ("by equating the coefficient of $n^{-s}$ in the identity of formal Dirichlet series $\sum_{n=1}^\infty T_n n^{-s} := \prod_{p \nmid N} (1 - T_p p^{-s} + p^{1-2s})^{-1} \prod_{p \mid N} (1 - T_p p^{-s})^{-1}$"), and §2.4, p. 17 ("Euler product: It admits the Euler product factorisation given by $L(f, s) = \prod_{p \nmid N} (1 - a_p p^{-s} + p^{1-2s})^{-1} \prod_{p \mid N} (1 - a_p p^{-s})^{-1}$, as can be seen by applying $\lambda$ to the formal identity (2.8) relating the Hecke operators $T_n$.").
- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, Theorem 11.1.10(1), p. 96 ("for all $n \ge 1$, $a_p a_n = a_{np} + \varepsilon(p)p^{k-1}a_{n/p}$, $a_q a_n = a_{nq}$", with $a_{n/p} = 0$ if $p \nmid n$, p. 95), with trivial character and $k = 2$, https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
