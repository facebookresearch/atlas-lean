# Absolute values of the eigenvalues of a primitive form at the primes dividing the level

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 1$ an integer with $\varepsilon(-1) = (-1)^k$, let
$f = \sum_{n \ge 1} a_n q^n$ be a [primitive form](primitive-forms-of-type-k-epsilon.md) of type $(k, \varepsilon)$ on
$\Gamma_0(N)$, and let $p$ be a prime dividing $N$. Then:

1. $a_p = 0$ if $p^2 \mid N$ and $\varepsilon$ is defined modulo $N/p$;
2. $|a_p| = p^{(k-1)/2}$ if $\varepsilon$ is not defined modulo $N/p$;
3. $|a_p| = p^{k/2 - 1}$ if $p^2 \nmid N$ and $\varepsilon$ is defined modulo $N/p$.

In particular $|a_p| < p^{k/2}$.

Here $N$ is the level of the primitive form $f$ itself.
[Rankin's bound](rankin-bound-for-the-mean-square-of-hecke-eigenvalues.md) applies this to the primitive form $f_0$ of a
level $M$ that divides the level of the eigenform it starts from, so that there these formulas hold at level $M$, with
the primes dividing $M$ in the place of those dividing $N$.

This is the rule of §1.8 of Deligne–Serre, who cite Li and Ogg for it and note that the third case does not occur for
$k = 1$. It is Theorem 3 (ii)–(iii) of Li, whose third case is the more precise $a_p^2 = \varepsilon(p) p^{k-2}$, with
$\varepsilon(p)$ the value at $p$ of $\varepsilon$ as a character modulo $N/p$.

## Depends on

- [Primitive forms of type (k, ε) on Γ₀(N)](primitive-forms-of-type-k-epsilon.md)

## Proof depends on

- [The Hecke operator $U_p$](../../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/two-cusp-reduction-span/hecke-u.md) and [its action on Fourier coefficients](../../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operator/q-coeff-hecke-u.md)
- [Hecke relations and Euler product of a primitive form](euler-product-of-a-primitive-form.md), for $f|U_p = a_p f$ when $p \mid N$
- [Old forms](old-submodule.md) and [the new subspace](mem-new-subspace.md) of type $(k,\varepsilon)$
- [Square of Li's Atkin–Lehner operator at a prime dividing the level once](square-of-li-s-atkin-lehner-operator.md)

## Expansion

The remaining inputs are:

- for $\varepsilon$ defined modulo $N/p$ and $p^2 \mid N$: the level-lowering property
  $U_p\colon S_k(N, \varepsilon)\to S_k(N/p, \varepsilon)$ (Li, Lemma 1, p. 287; p. 295, Case I i);
- for $\varepsilon$ defined modulo $N/p$ and $p^2 \nmid N$: the comparison $f|U_p = -p^{k/2-1} f|V_p^N$
  (Li, Lemmas 2 and 3, pp. 288–289; p. 295, Case I ii);
- for $\varepsilon$ not defined modulo $N/p$: Corollary 1 of Ogg's *On the eigenvalues of Hecke operators*, as Li applies it
  (p. 295, Case II).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.8, pp. 509–510.
- W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975), 285–315: Lemma 1, p. 287; Lemma 2, p. 288;
  Lemma 3, p. 289; Theorem 3 (ii)–(iii) and its proof, p. 295.
- A. P. Ogg, *On the eigenvalues of Hecke operators*, Math. Ann. 179 (1969), 101–108: Corollary 1, as cited in Li (1975),
  p. 295; not read.
- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 10 November 2003, §11.1, p. 96,
  Theorem 11.1.10(1)–(2), with the second level parameter equal to $1$.
