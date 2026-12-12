# Sign of a quadratic twist

For a normalized newform $g$ of weight $2$ and level $Q$, let $\varepsilon(g) \in \{\pm 1\}$ be its sign, defined by
$g(-1/(Q\tau)) = -\varepsilon(g) Q \tau^2 g(\tau)$. In terms of the
[Fricke involution](../the-fricke-involution-on-modular-forms-of-level/fricke-involution-on-weight-two-cusp-forms.md),
$(g \mid_2 W_Q)(\tau) = Q^{-1} \tau^{-2} g(-1/(Q\tau))$, this says $g \mid_2 W_Q = -\varepsilon(g) g$: the sign is minus the
[Fricke eigenvalue](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md) of $g$. With
$\Lambda(g, s) = Q^{s/2} (2\pi)^{-s} \Gamma(s) \sum_{n \ge 1} a_n(g) n^{-s}$, it is the sign in the
[functional equation](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md)
$\Lambda(g, 2 - s) = \varepsilon(g) \Lambda(g, s)$.

Let $f = \sum_{n \ge 1} a_n(f) q^n$ be a [normalized newform](../oldforms-and-level-raising/is-gamma0-newform.md) of
weight $2$ and level $N$, let $\chi$ be a primitive quadratic Dirichlet character of conductor $d$, and let
$f \otimes \chi$ be the [twist](twist-of-a-newform-by-a-quadratic-character.md) of $f$ by $\chi$. Suppose that
$\gcd(N, d^2)$ is squarefree, and write $N = N_1 N_2$ with $N_1$ prime to $d$ and $N_2$ a divisor of $d$ (so $N_2$ is
squarefree). Then

$$\varepsilon(f \otimes \chi) = \chi(-N_1) \prod_{p \mid N_2} \bigl(-a_p(f)\bigr) \cdot \varepsilon(f),$$

the product running over the primes $p$ dividing $N_2$.

## Expansion

This node is still to be broken down. A good expansion states and links, each with a source that proves it:

- the action of the Fricke involution $\tau \mapsto -1/(N_\chi \tau)$ on the twisted form, which gives the sign;
- the Atkin–Lehner eigenvalues of $f$ at the primes dividing $N_2$, which the sign needs when $\gcd(N, d^2)$ is
  squarefree but not $1$.

Oesterlé recalls the statement in §2.2 from Vignéras's account, without proof.

## Depends on

- [The twist of a weight-two newform by a quadratic character](twist-of-a-newform-by-a-quadratic-character.md), for $f \otimes \chi$
- [The Fricke matrix normalises $\Gamma_0(N)$ and acts on weight-two cusp forms as an involution](../the-fricke-involution-on-modular-forms-of-level/fricke-involution-on-weight-two-cusp-forms.md), for $W_Q$ and $g \mid_2 W_Q$
- [Fricke eigenvalue of a newform](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), for the existence of the sign $\varepsilon(g) \in \{\pm 1\}$
- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [Level and coefficients of a quadratic twist](level-and-coefficients-of-a-quadratic-twist.md), for the level $N_\chi = \operatorname{lcm}(N, d^2)$ of $f \otimes \chi$
- [Functional equation of the $L$-function of a newform](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), for the sign in the functional equation, whose $-\varepsilon$ there is $\varepsilon(g)$ here

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): §2.2 (p. 313), which gives, when $\gcd(N, d^2)$ has no square factor, the constant $\varepsilon(f \otimes \chi)$ of the functional equation of $\Lambda(f \otimes \chi, s)$ as $\chi(-N_1)$ times the product of the $-a_p(f)$ over the primes $p$ dividing $N_2$ times $\varepsilon(f)$, with $N = N_1 N_2$, $N_1$ prime to $d$ and $N_2$ a squarefree divisor of $d$; §2.1 (p. 313) for the sign $\varepsilon$, defined there by $f(-1/(N\tau)) = -\varepsilon N \tau^2 f(\tau)$, and the functional equation of $\Lambda(f, s)$. The functional equation there is printed as $\Lambda(f, 1 - s) = \varepsilon \Lambda(f, s)$; with this normalization of $\Lambda$ the symmetry is $s \mapsto 2 - s$, as in B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, (7.1) (p. 231).
- M.-F. Vignéras, *Valeur au centre de symétrie des fonctions L associées aux formes modulaires*, Séminaire Delange–Pisot–Poitou 1979–80, Birkhäuser, as cited by Oesterlé, p. 313 (not read).
