# Euler product, Hecke eigenvalues and Fricke sign of a weight-two newform

Let $f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i \tau}$, be a [normalized newform](../oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../hecke-operators/hecke-operator.md) $T_p$
for $p \nmid N$, with $a_1 = 1$. Let $L(f, s) = \sum_{n \ge 1} a_n n^{-s}$, and let $\varepsilon \in \{-1, 1\}$ be the
[Fricke eigenvalue of $f$](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), $f \mid_2 W_N = \varepsilon f$, that is
$f(-1/(N\tau)) = \varepsilon N \tau^2 f(\tau)$; this page writes the sign with that convention. Then:

1. $L(f, s)$ has the Euler product (Oesterlé's (2.1.1))

    $$L(f, s) = \prod_{p \mid N} (1 - a_p p^{-s})^{-1} \prod_{p \nmid N} (1 - a_p p^{-s} + p^{1 - 2s})^{-1},$$

    an identity of Dirichlet series in the half-plane where they converge absolutely;
2. the $a_p$ are real numbers; $|a_p| \le 2\sqrt p$ for every prime $p$; $a_p = 0$ if $p^2 \mid N$, and $a_p \in \{1, -1\}$ if $p \mid N$ and $p^2 \nmid N$;
3. if $N$ is squarefree, then $\varepsilon = \prod_{p \mid N} (-a_p)$.

The continuation and functional equation of $\Lambda(f, s)$ are the
[functional equation of the $L$-function of a newform](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), and its rapid decay in
vertical strips, which Oesterlé states in §2.1 (p. 313), is [rapid decay of `Λ(f, ·)` in vertical strips](../the-fricke-involution-on-modular-forms-of-level/rapid-decay-in-strips-completed-lfunctio.md).

The relations of 1 are those of a [normalized eigenform](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md)
of weight $2$ on $\Gamma_0(N)$, which $f$ is by the [Atkin–Lehner theory](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md) of newforms; that
theory also gives the values of $a_p$ for $p \mid N$ in 2 and the formula of 3. The reality of $a_p$ for
$p \nmid N$ is the [self-adjointness argument](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), and the bound $|a_p| \le 2\sqrt p$ is the
[Ramanujan–Petersson bound in weight two](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md).

Oesterlé's §2.1 (pp. 312–313) does not state that the $a_p$ are real. His $\varepsilon$ is $-1$ times the one here: he writes $f(-1/(N\tau)) = -\varepsilon N \tau^2 f(\tau)$ and, for squarefree $N$, $\varepsilon = -\prod_{p \mid N} (-a_p)$ (p. 313).

## Depends on

- [Is Gamma0 Newform](../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator](../hecke-operators/hecke-operator.md), for the eigenform condition
- [Fricke eigenvalue of a newform](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), for $\varepsilon$

## Proof depends on

- [Is Normalized Eigenform iff hecke T](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the relations of 1 and the Euler product (2.1.1)
- [Atkin–Lehner theory of weight-two newforms](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md), for $f$ being an eigenform of the $U_p$, the values of $a_p$ for $p \mid N$, and 3
- [Hecke eigenvalues of a weight-two eigenform at primes not dividing the level are real](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), for the reality of $a_p$, $p \nmid N$
- [Ramanujan–Petersson bound for weight-two newforms](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md), for $|a_p| \le 2\sqrt p$, $p \nmid N$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
