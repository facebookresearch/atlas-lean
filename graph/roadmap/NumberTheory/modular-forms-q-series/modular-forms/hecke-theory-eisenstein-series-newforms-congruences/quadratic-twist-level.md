# Exact level and coefficients of a quadratic twist

Let $N,d\ge 1$ be integers. Let $f$ be a normalized weight-two newform on $\Gamma_0(N)$
and $\chi$ a primitive quadratic Dirichlet character of conductor $d$, zero on nonunits.
Write $g=f\otimes\chi$ for the [normalized newform of level $N_\chi$](quadratic-twist-characterization.md)
characterized by its prime coefficients outside a finite set. For a form $h$ write
$h(\tau)=\sum_{n\ge 1}a_n(h)q^n$ with $q=e^{2\pi i\tau}$ in the upper half-plane.

If $\gcd(N,d^2)$ is squarefree, then

$$N_\chi=\operatorname{lcm}(N,d^2),\qquad a_n(g)=a_n(f)\chi(n)\quad(n\ge 1).$$

In particular the level is $Nd^2$ when $N$ and $d$ are coprime. For $d=1$ the character
is trivial and the formula leaves every coefficient unchanged.

## Depends on

- [The newform determined by a quadratic twist](quadratic-twist-characterization.md), for $g$ and $N_\chi$
- [Fourier coefficients](../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Squarefreeness](../../../../Algebra/divisibility-and-gcd/squarefree-elements/statement.md)

## Proof depends on

- [The finite sum of translates](../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/twist-fun.md) and [its Fourier expansion](../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/twist-fun-properties.md)
- [The explicit twist as a cusp eigenform](quadratic-twists-of-weight-two-newforms/exists-twist-fun-hecke-tlin.md), at the indicated level
- [The new subspace](oldforms-and-level-raising/new-submodule-gamma0.md), [Petersson pairing](../petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md) and [rescalings from lower levels](oldforms-and-level-raising/rescale-lin.md), for the orthogonality required for newness
- [The $U_p$ equations](newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms-proof/newforms-are-u-p-and-fricke-eigenforms.md) and [coefficients at bad primes](newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms-proof/hecke-eigenvalues-of-a-newform-at-primes-dividing-the-level.md), for the level-lowering tests at primes dividing $N$
- [Atkin–Lehner eigenvalues at squarefree exact divisors](quadratic-twists-of-weight-two-newforms/al-slash-of-squarefree.md), [the Fricke eigenvalue](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md) and [Fricke action on the sum of translates](quadratic-twists-of-weight-two-newforms/twist-fun-slash-fricke-gl.md), for the tests on the transformed form
- [Strong multiplicity one](quadratic-twists-of-weight-two-newforms/eq-of-finite-q-coeff-prime-ne.md), to identify the resulting newform with $g$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.2, p. 313 (not read; unverified).
