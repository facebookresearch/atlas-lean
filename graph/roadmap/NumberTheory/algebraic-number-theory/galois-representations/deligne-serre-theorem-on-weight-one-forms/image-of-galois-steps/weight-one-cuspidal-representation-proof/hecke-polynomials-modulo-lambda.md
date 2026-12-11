# Hecke polynomials of a weight-one cusp form modulo λ_ℓ

Keep the notation of
[Representations modulo ℓ attached to a weight-one cuspidal eigenform](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md):
$f \ne 0$ a cusp form of [type $(1, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md), an eigenvector of the $T_p$, $p \nmid N$, with eigenvalues
$a_p$; the number field $K$, Galois over $\mathbb{Q}$, with $a_p, \varepsilon(p) \in \mathcal{O}_K$; the set $L$ of primes that split
completely in $K$, and for $\ell \in L$ the place $\lambda_\ell$ of residue field $\mathbb{F}_\ell$ and the representation $\rho_\ell$ with
image $G_\ell$. Let $A$ be a constant with $|G_\ell| \le A$ for every $\ell \in L$, as given by
[the uniform bound](../../uniform-bound-on-the-images-of-the-representations-mod-l.md), and suppose that $K$ contains the
$n$-th roots of unity for every $n \le A$; enlarging $K$ to a Galois extension that contains them keeps these
properties, with a smaller set $L$. Let $Y$ be the finite set of the polynomials $(1 - \alpha T)(1 - \beta T)$ with
$\alpha, \beta \in K$ roots of unity of order at most $A$. Then for every prime $p \nmid N$ and every $\ell \in L$ with $\ell \ne p$
there is $R \in Y$ with

$$1 - a_p T + \varepsilon(p) T^2 \equiv R(T) \pmod{\lambda_\ell}.$$

This is the first part of §8.5 of Deligne–Serre.

Proof. Let $m \le A$ be the order of $h = F_{\rho_\ell,p} \in G_\ell$, defined since $p \nmid N\ell$, and write $m = \ell^a m'$ with
$\ell \nmid m'$. The eigenvalues $\bar\alpha, \bar\beta \in \overline{\mathbb{F}}_\ell$ of $h$ satisfy $x^m = 1$, hence $x^{m'} = 1$, as
$x \mapsto x^\ell$ is injective on $\overline{\mathbb{F}}_\ell$. The polynomial $X^{m'} - 1$ is separable over $\mathbb{F}_\ell$, and its $m'$ roots in
$K$, which contains them as $m' \le A$, are $\lambda_\ell$-integral with distinct reductions, since
$X^{m'} - 1 = \prod_\zeta (X - \zeta)$ reduces to a separable polynomial; so they reduce to all the roots of $X^{m'} - 1$ in
$\overline{\mathbb{F}}_\ell$, which therefore lie in the residue field $\mathbb{F}_\ell$. Hence $\bar\alpha$, $\bar\beta$ are the reductions of roots of
unity $\alpha$, $\beta \in K$ of order dividing $m'$, and $\det(1 - hT) = (1 - \bar\alpha T)(1 - \bar\beta T)$ is the reduction of
$R = (1 - \alpha T)(1 - \beta T) \in Y$. The congruence $\det(1 - F_{\rho_\ell,p} T) \equiv 1 - a_p T + \varepsilon(p) T^2$ modulo
$\lambda_\ell$ of the representations modulo $\ell$ gives the claim.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for cusp forms of type $(1, \varepsilon)$ and the operators $T_p$
- [Representations modulo ℓ attached to a weight-one cuspidal eigenform](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), for $K$, $L$, $\lambda_\ell$ and $\rho_\ell$
- [Uniform bound on the images of the representations modulo ℓ](../../uniform-bound-on-the-images-of-the-representations-mod-l.md), for the constant $A$

## Proof depends on

- [Representations modulo ℓ attached to a weight-one cuspidal eigenform](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), for the congruence of $\det(1 - F_{\rho_\ell,p} T)$ with $1 - a_p T + \varepsilon(p) T^2$
- [Uniform bound on the images of the representations modulo ℓ](../../uniform-bound-on-the-images-of-the-representations-mod-l.md), for $m \le A$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.5, p. 525 ("Quitte à agrandir le corps K (ce qui
  diminue L), on peut supposer qu'il contient toutes les racines n-ièmes de l'unité, pour n ≦ A. Soit Y l'ensemble des
  polynômes (1 − αT)(1 − βT), où α et β sont des racines de l'unité d'ordre ≦ A. Si p ∤ N, pour tout l ∈ L avec l ≠ p il
  existe R(T) ∈ Y tel que"); §8.2, p. 525, for the congruence.
