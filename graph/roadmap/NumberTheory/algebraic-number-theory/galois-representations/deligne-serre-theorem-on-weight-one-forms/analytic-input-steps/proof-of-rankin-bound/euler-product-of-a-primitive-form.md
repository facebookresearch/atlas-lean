# Hecke relations and Euler product of a primitive form

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 1$ an integer with $\varepsilon(-1) = (-1)^k$, and let
$f = \sum_{n \ge 1} a_n q^n$ be a [primitive form](primitive-forms-of-type-k-epsilon.md) of type $(k, \varepsilon)$ on
$\Gamma_0(N)$, with the Hecke operators $T_p$, $p \nmid N$, of
[modular forms of type (k, ε)](../../modular-forms-of-type-k-epsilon.md), and the operators $U_p$ acting on
$S_k(N, \varepsilon)$ for the primes $p \mid N$ by

$$f|U_p = \sum_{n \ge 1} a_{pn} q^n \qquad (p \mid N).$$

Then $f|T_p = a_p f$ for every prime $p \nmid N$ and $f|U_p = a_p f$ for every prime $p \mid N$, so that, for all $n \ge 1$,

$$a_{pn} = a_p a_n - \varepsilon(p) p^{k-1} a_{n/p} \quad (p \nmid N), \qquad a_{pn} = a_p a_n \quad (p \mid N),$$

where $a_{n/p} = 0$ when $p \nmid n$. Consequently $a_{mn} = a_m a_n$ for coprime $m$ and $n$, and, as formal power series in
$X$,

$$\sum_{r \ge 0} a_{p^r} X^r = \frac{1}{1 - a_p X + \varepsilon(p) p^{k-1} X^2} \quad (p \nmid N), \qquad \sum_{r \ge 0} a_{p^r} X^r = \frac{1}{1 - a_p X} \quad (p \mid N);$$

so, for every $s$ at which $\sum_n a_n n^{-s}$ converges absolutely,

$$\sum_{n \ge 1} a_n n^{-s} = \prod_{p \mid N} \frac{1}{1 - a_p p^{-s}} \prod_{p \nmid N} \frac{1}{1 - a_p p^{-s} + \varepsilon(p) p^{k-1-2s}}.$$

Here $N$ is the level of the primitive form $f$ itself.
[Rankin's bound](rankin-bound-for-the-mean-square-of-hecke-eigenvalues.md) applies this to the primitive form $f_0$ of a
level $M$ that divides the level of the eigenform it starts from, so that there these formulas hold at level $M$, with
the primes dividing $M$ in the place of those dividing $N$.

This is Theorem 3 (i) of Li and formula (1.7.2) of Deligne–Serre. The recursions follow from the eigenvalue equations by
the action of $T_p$ and $U_p$ on $q$-expansions, as the coefficient of $q$ in $f|T_p = a_p f$ is $a_p a_1 = a_p$. By induction
on $r$ they give $a_{p^r n} = a_{p^r} a_n$ for $p \nmid n$, hence multiplicativity, and the power series identities; the Euler
product of an absolutely convergent Dirichlet series with multiplicative coefficients then gives the last formula.

*Remark (Li's definition).* The definition of a primitive form is Li's definition of a normalized newform in her space $C_\varepsilon(N, 1) = S_k(N, \varepsilon)$, with the old forms
$G|B_d$, $(G|B_d)(z) = G(dz)$, of her §2. Her Petersson product is the "absolute" one (pp. 293–294): the integral of
$F(\tau) \overline{G(\tau)} y^{k-2}\, dx\, dy$ over a fundamental domain for a principal congruence subgroup, divided by its index
in $\Gamma(1)$. On $S_k(N, \varepsilon)$ it is a positive constant multiple of the Petersson product of
[primitive forms of type (k, ε)](primitive-forms-of-type-k-epsilon.md), so it has the same
orthogonal complements. Li shows that a newform has $a_1 \ne 0$, so that it can be normalized, and that
a normalized newform is determined by its eigenvalues for the $T_p$, $p \nmid N$ (p. 294). Deligne and Serre refer for the
definition to Atkin and Lehner when $\varepsilon = 1$, and to Deligne, Li and Miyake in general (§1.7); the operators are
their (1.6.1) and (1.6.2).

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for cusp forms of type $(k, \varepsilon)$ and the operators $T_p$
- [Primitive forms of type (k, ε) on Γ₀(N)](primitive-forms-of-type-k-epsilon.md)
- [The operator $U_p$ on cusp forms at primes dividing the level](up-on-cusp-forms-at-primes-dividing-the-level.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.
- [Primitive forms are $U_p$-eigenforms at primes dividing the level](primitive-forms-are-up-eigenforms.md)
- [The Hecke relations of a primitive form give multiplicativity and the local factors](../../../hecke-relations-of-primitive-forms/hecke-relations-multiplicative.md)

## Expansion


The linked inputs define the operator $U_p$ at primes dividing the level, identify its eigenvalue on a primitive form, and give multiplicativity and the formal local factors from the Hecke relations. The remaining steps are to compare Fourier coefficients in the $T_p$ and $U_p$ eigenvalue equations using (1.6.1)–(1.6.2) to obtain the Hecke recursions, and to justify the passage from the formal local factors to the Euler product wherever the Dirichlet series converges absolutely.

## Sources

- W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975), 285–315: Introduction, pp. 285–286 (the spaces
  $C_\varepsilon(M, N)$ and their Hecke operators); Lemma 1 and the Fourier expansions of $F|U_q$ and $F|T_p$, and the
  operators $B_d$, p. 287; §2, p. 290 (the old forms); Theorem 2, p. 292; pp. 293–294 (the Petersson inner product, the
  definition of newforms and of normalized forms, and the uniqueness of a normalized newform with given eigenvalues);
  Theorem 3 (i) and its proof, p. 295.
- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): formulas (1.6.1)–(1.6.2) and §1.7, (1.7.1)–(1.7.2), p. 509.
