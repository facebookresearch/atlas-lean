# Symmetric square of a weight-two Hecke eigenform with real coefficients at the primes dividing the level

Let $N \ge 1$, let $f = \sum_{n \ge 1} a_n q^n$ be a cusp form of weight $2$ for $\Gamma_0(N)$ that is a
[normalized eigenform](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), with $a_p$ real
for every prime $p \mid N$, let $\lambda$ be the completely multiplicative function with $\lambda(p) = -1$ for every prime $p$, and let

$$L(\mathrm{Sym}^2 f, w) = \prod_{p \nmid N} (1 - p^{1 - w})^{-1}\, L(f, \tfrac w2)\, L(f \otimes \lambda, \tfrac w2)
= \zeta(w - 1) \prod_{p \mid N} (1 - p^{1 - w})\, L(f, \tfrac w2)\, L(f \otimes \lambda, \tfrac w2),$$

as in Oesterlé's §2.3, where $L(f, s) = \sum_n a_n n^{-s}$ and $L(f \otimes \lambda, s) = \sum_n \lambda(n) a_n n^{-s}$, a Dirichlet series
converging absolutely for $\operatorname{Re} w > 4$. Then:

1. $L(\mathrm{Sym}^2 f, w)$ extends to a holomorphic function on an open set containing the half-plane $\operatorname{Re} w \ge 2$;
2. its value at $w = 2$ is not $0$.

The $a_p$ are real at every prime, at $p \nmid N$ by the
[reality of the Hecke eigenvalues](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), and so all the
$a_n$ are real, by the Hecke relations. At a prime $p \nmid N$, with $1 - a_p X + p X^2 = (1 - \gamma_p X)(1 - \gamma'_p X)$, the factor of the Rankin–Selberg series
$R(w) = \sum_n |a_n|^2 n^{-w}$ is that of $L(\mathrm{Sym}^2 f, w)\, \zeta_p(w - 1) / \zeta_p(2w - 2)$, as the $a_n$ are real: so
$T(w) = \zeta^{(N)}(2w - 2)\, R(w) = \zeta^{(N)}(w - 1)\, L(\mathrm{Sym}^2 f, w)$ up to the factors at the primes dividing $N$, where
$\zeta^{(N)}$ omits them. By [Rankin's theorem](../../../algebraic-number-theory/galois-representations/galois-representations-and-automorphic-forms/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-the-rankin-selberg-continuation/rankin-selberg-convolution-continuation.md)
with $k = 2$ and $g = f$, $T(w) = L_{f,f}(w - 1)$ is meromorphic on $\mathbb{C}$, holomorphic except for a simple pole at $w = 2$ of
positive residue. With the holomorphy and the simple zero at $1$ of $1/\zeta$ on $\operatorname{Re} \ge 1$, the identity
continues $L(\mathrm{Sym}^2 f, w)$ as in 1, and the pole of $T$ at $2$ against that of $\zeta^{(N)}(w - 1)$ gives 2.

This is the [symmetric square of a weight-two newform](symmetric-square-of-weight-two-newform.md) for the forms to which its
proof applies; a newform satisfies the hypotheses by the Atkin–Lehner theory of newforms. For an eigenform that is not a
newform, $a_p$ at a prime $p \mid N$ is an eigenvalue of $U_p$ on an old form and need not be real.

## Depends on

- [Is Normalized Eigenform iff hecke T](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for normalized eigenforms of weight $2$ on $\Gamma_0(N)$

## Proof depends on

- [Hecke eigenvalues of a weight-two eigenform at primes not dividing the level are real](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), for the reality of the $a_p$, $p \nmid N$
- [Rankin's theorem on the convolution of two cusp forms on Γ₀(N)](../../../algebraic-number-theory/galois-representations/galois-representations-and-automorphic-forms/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-the-rankin-selberg-continuation/rankin-selberg-convolution-continuation.md), with $k = 2$ and $g = f$, for the continuation of $T$ and its positive residue at $2$
- [Is Normalized Eigenform iff hecke T](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the Hecke relations of the $a_n$, which give the Euler factors of $R$
- [The local Rankin–Selberg identity](../l-functions-of-modular-forms/rankin-selberg-local-identity.md), for the identity of the local factors at $p$ of $R$, $L(f, s)$ and $L(f \otimes \lambda, s)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.3, (2.3.1)–(2.3.4), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
