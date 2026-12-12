# Weight-two cusp forms on $\Gamma_0(24)$: a line of Hecke eigenforms, all new

The space $S_2(\Gamma_0(24))$ of [cusp forms](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$
for the [congruence subgroup $\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) has
dimension $1$ over $\mathbb{C}$. Every nonzero $f \in S_2(\Gamma_0(24))$ is an eigenvector of the
[Hecke operator $T_\ell$](../../../../not-yet-classified/hecke-operator/hecke-tlin-2.md) for every prime $\ell$ not dividing $24$
and of the [Hecke operator $U_p$](../../../../not-yet-classified/hecke-operator/hecke-ulin-2.md) for $p = 2, 3$, the primes
dividing $24$, and lies in the [new subspace](../../oldforms-and-level-raising/new-submodule-gamma0.md) of
$S_2(\Gamma_0(24))$. Hence an $f \in S_2(\Gamma_0(24))$ whose first Fourier coefficient is $a_1(f) = 1$ is a
[normalized newform](../../oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $24$.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Cusp form](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_0(24))$
- [Hecke TLin](../../../../not-yet-classified/hecke-operator/hecke-tlin-2.md), for $T_\ell$
- [Hecke ULin](../../../../not-yet-classified/hecke-operator/hecke-ulin-2.md), for $U_p$
- [New Submodule Gamma0](../../oldforms-and-level-raising/new-submodule-gamma0.md), for the new subspace
- [Is Gamma0 Newform](../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms

## Proof depends on

- [Dimension of the weight-two cusp forms on $\Gamma_0(N)$](../../spaces-of-modular-forms-on-arithmetic-subgroups/dimension-of-weight-two-cusp-forms-on-gamma0-n.md), for $\dim S_2(\Gamma_0(M))$, the genus of $X_0(M)$, at $M = 24$ and at the proper divisors $M$ of $24$
- [Is Normalized Eigenform iff hecke TLin](../../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-tlin.md), for the normalized eigenforms
- [Hecke T eq smul iff](../../normalized-hecke-eigenforms-of-weight-two-on-n/hecke-t-eq-smul-iff.md), for the eigenvalue of $T_\ell$ read off the coefficients
- [Hecke U eq smul iff](../../normalized-hecke-eigenforms-of-weight-two-on-n/hecke-u-eq-smul-iff.md), for the eigenvalue of $U_p$ read off the coefficients

The rest of its proof is that of the source below: the genus $1$ of $X_0(24)$ ($24 \in \mathfrak{M}_1$) and the genus $0$ of
$X_0(M)$ for the proper divisors $M = 1, 2, 3, 4, 6, 8, 12$ of $24$ (all in $\mathfrak{M}_0$), from Ligozat's lists (p. 13).

## Remarks

The source's claims beyond the statement above. Ligozat, pp. 15–16, takes $G = \Gamma_0(N)$, refers to Ogg [27] for the
definition and properties of the Hecke operators $T(n)$, $n \ge 1$, acting on $\langle\Gamma_0(N), 2\rangle$, and uses
Proposition 2.1.2: the formal identity
$\sum_{n \ge 1} T(n) n^{-s} = \prod_p (1 - T(p) p^{-s} + \varepsilon'(p) p^{1-2s})^{-1}$, with $\varepsilon'(p) = 0$ for
$p \mid N$ and $\varepsilon'(p) = 1$ otherwise.

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 16 (for $N \in \mathfrak{M}_1$, $\langle\Gamma_0(N), 2\rangle_0$ has dimension $1$ over $\mathbb{C}$ and every nonzero
  cusp form in it is an eigenvector of $T(n)$ for every $n$);
  p. 12, §1.3 (the genus $p_0(N)$ of $X_N$, and the set $\mathfrak{M}_k$ of levels $N$ with $p_0(N) = k$);
  p. 13 (the lists $\mathfrak{M}_0 = \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25\}$ and
  $\mathfrak{M}_1 = \{11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49\}$);
  pp. 15–16 (the Hecke operators $T(n)$ and Proposition 2.1.2, as under Remarks).
