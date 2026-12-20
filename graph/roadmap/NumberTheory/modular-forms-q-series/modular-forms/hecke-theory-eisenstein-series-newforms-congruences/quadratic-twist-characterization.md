# The newform determined by a quadratic twist

Let $N,d$ be positive integers. Let $f$ be a normalized newform of weight two on
$\Gamma_0(N)$: a cusp form orthogonal to the old forms, with $a_1(f)=1$ and
$T_p f=a_p(f)f$ for every prime $p\nmid N$. Here $a_n$ denotes the coefficient of $q^n$
at infinity, with $q=e^{2\pi i\tau}$ and $\operatorname{Im}\tau>0$.
Let $\chi$ be a primitive quadratic Dirichlet character of conductor $d$, extended by zero
on nonunits. We allow the trivial character of conductor one.

There is exactly one pair consisting of a positive integer $N_\chi$ and a normalized newform
$g$ of weight two on $\Gamma_0(N_\chi)$ for which

$$a_p(g)=a_p(f)\chi(p)\qquad\text{for all but finitely many primes }p.$$

Write $f\otimes\chi=g$. The [level and all coefficients](quadratic-twist-level.md) and
the [Fricke sign](quadratic-twist-sign.md) have explicit formulas when $\gcd(N,d^2)$ is squarefree.

## Depends on

- [Normalized weight-two newforms](oldforms-and-level-raising/is-gamma0-newform.md)
- [Fourier coefficients](../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Prime numbers](../../../primes-primality/prime-number.md)
- [Hecke operators](hecke-operators-on-q-expansions/hecke-operators/hecke-operator.md) and [Hecke operators on weight-two cusp forms](../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), in particular the [prime operators away from the level](hecke-operators-on-q-expansions/hecke-operator/hecke-tlin-2.md)

## Proof depends on

- [The explicit quadratic twist](quadratic-twists-of-weight-two-newforms/exists-twist-fun-hecke-tlin.md), for a nonzero cusp form with the prescribed eigenvalues away from $\operatorname{lcm}(N,d^2)$
- [A primitive form with the given Hecke eigenvalues](../../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/eigenforms-have-the-eigenvalues-of-a-primitive-form.md), in weight two with trivial character, for existence
- [Strong multiplicity one](quadratic-twists-of-weight-two-newforms/eq-of-finite-q-coeff-prime-ne.md), for uniqueness even across different levels and different finite exceptional sets

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §§2.1–2.2, pp. 312–313 (not read; unverified).
- The secondary reference for the twist is M.-F. Vignéras, *Valeur au centre de symétrie des fonctions L associées aux formes modulaires*, Séminaire Delange–Pisot–Poitou 1979–80, Birkhäuser, as cited by Oesterlé, §2.2, p. 313 (not read; unverified).
