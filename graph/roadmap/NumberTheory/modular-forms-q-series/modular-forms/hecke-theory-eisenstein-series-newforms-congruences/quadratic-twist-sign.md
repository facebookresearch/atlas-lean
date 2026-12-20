# Fricke action and root number of a quadratic twist

Let $f$ be a normalized weight-two newform on $\Gamma_0(N)$, $N\ge1$, and $\chi$ a primitive
quadratic Dirichlet character of conductor $d\ge1$, extended by zero on nonunits. Let
$g=f\otimes\chi$ be the [twisted newform](quadratic-twist-characterization.md) of level $N_\chi$.
For either newform $h$ of level $M$ use the sign $\varepsilon(h)\in\{1,-1\}$ defined by

$$h(-1/(M\tau))=-\varepsilon(h) M\tau^2 h(\tau)\qquad(\operatorname{Im}\tau>0).$$

The Fricke eigenvalue in this convention is $-\varepsilon(h)$. With $a_n(h)$ the coefficient of
$e^{2\pi i n\tau}$ at infinity, the completed function given for $\operatorname{Re}s>2$ by

$$\Lambda(h,s)=M^{s/2}(2\pi)^{-s}\Gamma(s)\sum_{n\ge1}a_n(h)n^{-s}$$

satisfies $\Lambda(h,2-s)=\varepsilon(h)\Lambda(h,s)$ by continuation.

Suppose $\gcd(N,d^2)$ is squarefree. Write $N=N_1N_2$ with $N_1$ prime to $d$ and $N_2$ a
squarefree divisor of $d$. Then the sign giving the above transformation at $M=N_\chi$ is

$$\varepsilon(g)=\chi(-N_1)\left(\prod_{p\mid N_2}(-a_p(f))\right)\varepsilon(f),$$

with one factor per prime divisor of $N_2$ and empty product one. In the coprime case
$N_2=1$ the sign is $\varepsilon(g)=\chi(-N)\varepsilon(f)$.

## Depends on

- [The newform determined by a quadratic twist](quadratic-twist-characterization.md)
- [Prime numbers](../../../primes-primality/prime-number.md), [squarefreeness](../../../../Algebra/divisibility-and-gcd/squarefree-elements/statement.md) and [Fourier coefficients](../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Fricke operator](the-fricke-involution-on-modular-forms-of-level/fricke-2.md) and [Fricke eigenvalue of a newform](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), with the opposite sign convention for the eigenvalue
- [Completed $L$-function](the-fricke-involution-on-modular-forms-of-level/completed-lfunction.md)

## Proof depends on

- [Exact level and coefficients](quadratic-twist-level.md) and [the Fourier expansion of the explicit twist](../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/twist-fun-properties.md), to use the translate formula for $g$
- [Fricke action on the sum of translates](quadratic-twists-of-weight-two-newforms/twist-fun-slash-fricke-gl.md), with $A=N_1$ and $B=N_2$
- [Atkin–Lehner eigenvalue at a squarefree exact divisor](quadratic-twists-of-weight-two-newforms/al-slash-of-squarefree.md), for the complementary factor $N_2$ even when $N$ itself is not squarefree
- [Dirichlet series of the completed function](the-fricke-involution-on-modular-forms-of-level/completed-lfunction-eq-lseries.md) and [functional equation](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), for the interpretation of the sign

## Sources

- For the sign formula, Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §§2.1–2.2, pp. 312–313 (not read; unverified). The reflection used here is $2-s$, not the $1-s$ reported for §2.1, p. 313 (not read; unverified).
- For the reflection $s\mapsto 2-s$ in this normalization, B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, (7.1), p. 231 (not read; unverified).
