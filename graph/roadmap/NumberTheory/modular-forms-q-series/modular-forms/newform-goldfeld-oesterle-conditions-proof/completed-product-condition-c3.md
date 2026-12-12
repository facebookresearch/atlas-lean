# Completed product for Goldfeld's condition (C3) from a weight-two newform

Let $f$ be a normalized newform of weight $2$ and level $N$, let $K$ be an imaginary
quadratic field of discriminant $-d$, $d > 4$, with $d$ prime to $N$ and $\chi = \left(\frac{-d}{\cdot}\right)$ such that
$\chi(-N) = 1$, let $\lambda$ be the completely multiplicative function with $\lambda(p) = -1$, and put
$M = N/(4\pi^2)$, $\gamma(s) = M^s \Gamma(s)^2$,

$$\Psi(s) = L(f, s) L(f \otimes \lambda, s), \qquad G(s) = \frac{L(f \otimes \chi, s)}{L(f \otimes \lambda, s)}.$$

Then $d^s \gamma(s) \Psi(s) G(s) = \Lambda(f, s) \Lambda(f \otimes \chi, s)$, where $\Lambda(g, s) = Q^{s/2} (2\pi)^{-s} \Gamma(s) L(g, s)$ for a
normalized newform $g$ of level $Q$. Consequently, if $L(f, s)$ has a zero of order at least $3$ at $s = 1$, the
function $d^s \gamma(s) \Psi(s) G(s)$ extends to an entire function on $\mathbb{C}$, of rapid decay at infinity in
vertical strips, invariant under $s \mapsto 2 - s$, with a zero of order at least $3$ at $s = 1$: condition (C3)
of Oesterlé's form of Goldfeld's criterion.

The identity: $\Psi G = L(f, s) L(f \otimes \chi, s)$, the level of $f \otimes \chi$ is $N d^2$ by the
[twist](../quadratic-twists-of-newforms/sign-of-a-quadratic-twist-of-conductor-prime-to-the-level.md), and $N^{s/2} (N d^2)^{s/2} (2\pi)^{-2s} = d^s (N / 4\pi^2)^s = d^s M^s$. Write
$\varepsilon(g)$ for the [Fricke eigenvalue](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md) of a newform $g$ of level $Q$,
$g \mid_2 W_Q = \varepsilon(g) g$; this page writes the sign with that convention, in which the twist relation
$\varepsilon(f \otimes \chi) = \chi(-N) \varepsilon(f)$ of the [twist](../quadratic-twists-of-newforms/sign-of-a-quadratic-twist-of-conductor-prime-to-the-level.md) page also holds, as changing the convention changes both
signs. By the [functional equation](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md)
$\Lambda(g, 2 - s) = -\varepsilon(g) \Lambda(g, s)$, for $g = f$ and $g = f \otimes \chi$, and the
[rapid decay](../the-fricke-involution-on-modular-forms-of-level/rapid-decay-in-strips-completed-lfunctio.md) of both in vertical strips (for $f$ on $\Gamma_0(N)$ and $f \otimes \chi$ on $\Gamma_0(N d^2)$), the product is entire, of rapid decay, and satisfies
$\Lambda(f, 2 - s) \Lambda(f \otimes \chi, 2 - s) = \varepsilon(f) \varepsilon(f \otimes \chi) \Lambda(f, s) \Lambda(f \otimes \chi, s)$, with
$\varepsilon(f \otimes \chi) = \chi(-N) \varepsilon(f) = \varepsilon(f)$, so that the sign is $\varepsilon(f)^2 = 1$. The zero of order at least $3$
of $L(f, s)$ at $s = 1$ is one of $\Lambda(f, s)$, as $N^{s/2} (2\pi)^{-s} \Gamma(s)$ does not vanish at $1$, and
$\Lambda(f \otimes \chi, s)$ is entire.

## Depends on

- [The twist of a weight-two newform by a quadratic character](../quadratic-twists-of-newforms/twist-of-a-newform-by-a-quadratic-character.md), for $f \otimes \chi$
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$

## Proof depends on

- [Functional equation of the $L$-function of a newform](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), for the continuation and functional equation of $\Lambda(f, s)$ and $\Lambda(f \otimes \chi, s)$
- [Fricke eigenvalue of a newform](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), for $\varepsilon(f)$ and $\varepsilon(f \otimes \chi)$
- [Rapid decay of `Λ(f, ·)` in vertical strips](../the-fricke-involution-on-modular-forms-of-level/rapid-decay-in-strips-completed-lfunctio.md), for the rapid decay of $\Lambda(f, s)$ and $\Lambda(f \otimes \chi, s)$ in vertical strips
- [Level, coefficients and sign of a quadratic twist of conductor prime to the level](../quadratic-twists-of-newforms/sign-of-a-quadratic-twist-of-conductor-prime-to-the-level.md), for the level $N d^2$ and the sign $\chi(-N) \varepsilon(f)$ of $f \otimes \chi$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C3) of §3 and §4.1, Proposition 2 and its proof (the sign of the functional equation is $+1$ because $\chi(-N) = 1$, §2.2), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
