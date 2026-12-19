# Height of the Heegner point under a modular parametrization

Let $N > 1$, let $f$ be a normalized newform of weight $2$ and level $N$ with rational Fourier coefficients, let $E$ be an
elliptic curve over $\mathbb{Q}$ with a [modular parametrization](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md)
$\pi \colon X_0(N) \to E$ over $\mathbb{Q}$ sending the cusp $\infty$ to $O$, and let $\omega$ be a Néron differential of $E$,
normalized so that $\pi^*(\omega) = c\, \omega_f$ with an integer $c > 0$, where $\omega_f = 2\pi i f(z)\, dz$. Let $K$ be an
imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo $4N$, $H$ its Hilbert class field,
$x$ a [Heegner point of discriminant $D$](simple-transitivity-on-heegner-points.md), $c_1 \in J_0(N)(H)$ the sum of
the conjugates under $\operatorname{Gal}(H/K)$ of the class of $(x) - (\infty)$, and $c_{1, f}$ its projection to the
$f$-isotypical component. Then the point

$$
P_K = \sum_{\sigma \in \operatorname{Gal}(H/K)} \pi(x^\sigma),
$$

the sum taken in $E(H)$, lies in $E(K)$; its canonical height does not depend on the choice of $x$; and, with the canonical heights
of $E$ and of $J_0(N)$ taken over $K$ (the [Néron–Tate heights](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)),

$$
\hat h(P_K) = \hat h(c_{1, f})\, \deg(\pi), \qquad
\lVert\omega\rVert^2 = \iint_{E(\mathbb{C})} \lvert \omega \wedge \bar\omega \rvert = \frac{c^2\, \lVert\omega_f\rVert^2}{\deg(\pi)}.
$$

## Depends on

- [Modular parametrization of an elliptic curve over $\mathbb{Q}$](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md), for $\pi$ and $c$
- [Galois orbits and prime choices for Heegner points](galois-orbits-and-prime-choices-for-heegner-points.md), for the Heegner points and the action of $\operatorname{Gal}(H/K)$
- [The Néron–Tate height of an abelian variety over a number field](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for the $f$-isotypical component
- [Primitive forms of type (k, ε) on Γ₀(N)](../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), with $k = 2$ and $\varepsilon = 1$, for normalized newforms

## Proof depends on

- [Heegner points are rational over the Hilbert class field](rationality-of-heegner-points.md), for $x^\sigma$ and $P_K \in E(K)$
- [Galois and Atkin–Lehner action on Heegner points](simple-transitivity-on-heegner-points.md), for relating choices of $x$ in the comparison of canonical heights
- [Atkin–Lehner involutions on a modular parametrization](../complex-conjugation-and-the-trace/atkin-lehner-involutions-on-a-modular-parametrization.md), for the sign and the torsion translation under the involution

The rest of its proof is that of the source below.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter V, §2, p. 310 (the point $P_K$ and the
  two formulas, the heights taken over $K$). The statement here uses only independence of the height, not the sign-only assertion about the point on p. 310.
