# Hecke eigenvalues at $2$ and $3$ of the normalized cusp form on $\Gamma_0(24)$

Let $f$ be the [cusp form](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for
[$\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) whose first Fourier
coefficient is $1$. Then the [Hecke operators $U_2$ and $U_3$](../../../../not-yet-classified/hecke-operator/hecke-ulin-2.md)
act on $f$ by

$$U_2 f = 0, \qquad U_3 f = -f,$$

and the Fourier coefficients of $f$ at $2$ and $3$ are $a_2(f) = 0$ and $a_3(f) = -1$.

## Depends on

- [Cusp form](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for cusp forms of weight $2$
- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Hecke ULin](../../../../not-yet-classified/hecke-operator/hecke-ulin-2.md), for $U_2$ and $U_3$

## Proof depends on

- [The normalized cusp form on $\Gamma_0(24)$ is $\eta(2z)\eta(4z)\eta(6z)\eta(12z)$](normalized-cusp-form-on-gamma0-24-is-an-eta-product.md), for the coefficients of $f$
- [Weight-two cusp forms on $\Gamma_0(24)$: a line of Hecke eigenforms, all new](weight-two-cusp-forms-on-gamma0-24.md), for $f$ being an eigenvector of $U_2$ and $U_3$
- [Hecke U eq smul iff](../../normalized-hecke-eigenforms-of-weight-two-on-n/hecke-u-eq-smul-iff.md), for the eigenvalue read off the coefficients

The rest of its proof is that of the source below: the expansion of $f$ (p. 30), from which Ligozat reads the eigenvalues
at the primes dividing $24$ as the coefficients $a_2$ and $a_3$ (p. 31, table (3.1.3)).

## Remarks

The source's claims beyond the statement above. Ligozat's Hecke operators $T(n)$, pp. 15–16: « On suppose maintenant
que $G = \Gamma_0(N)$. On renvoie à Ogg [27] pour la définition des opérateurs de Hecke $T(n)$ ($n \geqslant 1$) et leurs
propriétés. $T(n)$ est un opérateur sur l'espace vectoriel $\langle\Gamma_0(N),2\rangle$. On utilisera la
PROPOSITION 2.1.2 : Les opérateurs de Hecke vérifient l'identité formelle :
$\sum_{n=1}^{\infty} T(n).n^{-s} = \prod_{p \text{ premier}} (1-T(p).p^{-s}+\varepsilon'(p).p^{1-2s})^{-1}$ où
$\varepsilon'(p) = 0$ si $p$ divise $N$, $\varepsilon'(p) = 1$ sinon. » and p. 16: « En particulier, si $f$ est
normalisée et vecteur propre de $T(n)$ pour tout $n$, soit : $f|T(n) = \lambda(n).f$ on a, désignant par $D(s)$ la série
de Dirichlet de $f$ : $D(s) = \sum_{n=1}^{\infty} a_n.n^{-s} = \prod_{p \text{ premier}} (1-a_p.p^{-s}+\varepsilon'(p).p^{1-2s})^{-1}$
où $a_p = \lambda(p)$. »

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 31 (« On en déduit enfin, pour chacune de ces huit valeurs de $N$, les valeurs propres des opérateurs de Hecke $T(p)$, pour $p$ divisant $N$. Ce sont les coefficients $a_p$ de la série de Fourier de la forme parabolique normalisée, d'après (2.1.2). »), table (3.1.3), column $24$: $\lambda(p_1) = 0$, $\lambda(p_2) = -1$, with $N = p_1^{n_1} . p_2^{n_2}$, $p_1 < p_2$;
  p. 30, the expansion of the normalized cusp form for $N = 24$: « $q - q^3 - 2q^5 + q^9 + 4q^{11} - 2q^{13} + O(q^{14})$ »;
  pp. 15–16 (the Hecke operators $T(n)$ and Proposition 2.1.2, quoted under Remarks).
