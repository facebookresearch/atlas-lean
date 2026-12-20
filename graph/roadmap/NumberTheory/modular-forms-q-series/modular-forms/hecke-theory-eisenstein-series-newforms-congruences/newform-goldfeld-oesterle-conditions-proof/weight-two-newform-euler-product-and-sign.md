# Hecke eigenvalues and Fricke sign of a weight-two newform

Let $f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i \tau}$, be a [normalized newform](../oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../hecke-operators-on-q-expansions/hecke-operators/hecke-operator.md) $T_p$
for $p \nmid N$, with $a_1 = 1$, and let $\varepsilon \in \{-1, 1\}$ be the
[Fricke eigenvalue of $f$](../../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), $f \mid_2 W_N = \varepsilon f$, that is
$f(-1/(N\tau)) = \varepsilon N \tau^2 f(\tau)$; this page writes the sign with that convention. Then:

1. the $a_p$ are real numbers; $|a_p| \le 2\sqrt p$ for every prime $p$; $a_p = 0$ if $p^2 \mid N$, and $a_p \in \{1, -1\}$ if $p \mid N$ and $p^2 \nmid N$;
2. if $N$ is squarefree, then $\varepsilon = \prod_{p \mid N} (-a_p)$.

For Oesterlé's Euler product (2.1.1), see
[Hecke relations and Euler product of a weight-two newform on $\Gamma_0(N)$](../../petersson-inner-product-and-l-functions/l-functions-of-modular-forms/hecke-relations-and-euler-product-of-a-weight-two-newform.md).
The continuation and functional equation of $\Lambda(f, s)$ are the
[functional equation of the $L$-function of a newform](../../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), and its rapid decay in
vertical strips, which Oesterlé states in §2.1 (p. 313), is [rapid decay of `Λ(f, ·)` in vertical strips](../the-fricke-involution-on-modular-forms-of-level/rapid-decay-in-strips-completed-lfunctio.md).

The [Atkin–Lehner theory](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md) of newforms gives the values of $a_p$ for $p \mid N$ in 1
and the formula of 2. The reality of $a_p$ for
$p \nmid N$ is the [self-adjointness argument](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), and the bound $|a_p| \le 2\sqrt p$ is the
[Ramanujan–Petersson bound in weight two](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md).

Oesterlé's §2.1 (pp. 312–313) does not state that the $a_p$ are real. His $\varepsilon$ is $-1$ times the one here: he writes $f(-1/(N\tau)) = -\varepsilon N \tau^2 f(\tau)$ and, for squarefree $N$, $\varepsilon = -\prod_{p \mid N} (-a_p)$ (p. 313).

## Depends on

- [Is Gamma0 Newform](../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator](../hecke-operators-on-q-expansions/hecke-operators/hecke-operator.md), for the eigenform condition
- [Fricke eigenvalue of a newform](../../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), for $\varepsilon$

## Proof depends on

- [Atkin–Lehner theory of weight-two newforms](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md), for the values of $a_p$ for $p \mid N$ in 1, and 2
- [Hecke eigenvalues of a weight-two eigenform at primes not dividing the level are real](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), for the reality of $a_p$, $p \nmid N$
- [Ramanujan–Petersson bound for weight-two newforms](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md), for $|a_p| \le 2\sqrt p$, $p \nmid N$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
