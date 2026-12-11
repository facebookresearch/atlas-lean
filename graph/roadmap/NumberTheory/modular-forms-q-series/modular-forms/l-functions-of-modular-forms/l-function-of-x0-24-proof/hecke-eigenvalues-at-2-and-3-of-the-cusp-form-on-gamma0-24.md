# Hecke eigenvalues at $2$ and $3$ of the normalized cusp form on $\Gamma_0(24)$

Let $f$ be the [cusp form](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for
[$\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) whose first Fourier
coefficient is $1$. Then the [Hecke operators](../../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
$T(2)$ and $T(3)$ act on $f$ by

$$f \mid T(2) = 0, \qquad f \mid T(3) = -f,$$

and the Fourier coefficients of $f$ at $2$ and $3$ are $a_2(f) = 0$ and $a_3(f) = -1$.

## Depends on

- [Cusp form](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for cusp forms of weight $2$
- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for $T(2)$ and $T(3)$

## Proof depends on

- [The normalized cusp form on $\Gamma_0(24)$ is $\eta(2z)\eta(4z)\eta(6z)\eta(12z)$](normalized-cusp-form-on-gamma0-24-is-an-eta-product.md), for the coefficients of $f$
- [Weight-two cusp forms on $\Gamma_0(24)$: a line of Hecke eigenforms, all new](weight-two-cusp-forms-on-gamma0-24.md), for $f$ being an eigenvector of $T(2)$ and $T(3)$
- [Hecke T eq smul iff](../../normalized-hecke-eigenforms-of-weight-two-on-n/hecke-t-eq-smul-iff.md), for the eigenvalue read off the coefficients
- [Hecke U eq smul iff](../../normalized-hecke-eigenforms-of-weight-two-on-n/hecke-u-eq-smul-iff.md), for the eigenvalue read off the coefficients

The rest of its inputs are listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links the action of the Hecke operators $T(p)$ of
level $24$ on Fourier coefficients, by which Ligozat reads the eigenvalues at the primes dividing $N$ as the
coefficients $a_p$ of the normalized cusp form (p. 31, « d'après (2.1.2) »): that Shimura's $T_p$ on $S_2(\Gamma_0(24))$
is the operator whose eigenforms the two pages above characterize by their $q$-coefficients, $U_p$ for $p = 2, 3$.

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 31 (« On en déduit enfin, pour chacune de ces huit valeurs de $N$, les valeurs propres des opérateurs de Hecke $T(p)$, pour $p$ divisant $N$. Ce sont les coefficients $a_p$ de la série de Fourier de la forme parabolique normalisée, d'après (2.1.2). »), table (3.1.3), column $24$: $\lambda(p_1) = 0$, $\lambda(p_2) = -1$, with $N = p_1^{n_1} . p_2^{n_2}$, $p_1 < p_2$;
  p. 30, the expansion of the normalized cusp form for $N = 24$: « $q - q^3 - 2q^5 + q^9 + 4q^{11} - 2q^{13} + O(q^{14})$ ».
