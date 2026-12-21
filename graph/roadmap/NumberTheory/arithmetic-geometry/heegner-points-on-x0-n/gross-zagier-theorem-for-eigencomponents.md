# Gross–Zagier theorem for eigencomponents

Let $N > 1$, let $K$ be an imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo
$4N$, with class number $h$ and $u$ as for the
[theta series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md),
let $H$ be its Hilbert class field, $J$ the Jacobian of $X_0(N)$, $x$ a
[Heegner point of discriminant $D$](galois-and-atkin-lehner-action-on-heegner-points.md), and $c \in J(H)$ the class of
$(x) - (\infty)$. For a character $\chi$ of $\operatorname{Gal}(H/K)$ put $c_\chi = \sum_{\sigma} \chi^{-1}(\sigma)\, c^\sigma$ in
$J(H) \otimes \mathbb{C}$, and for a normalized newform $f$ of weight $2$ and level $N$ let $c_{\chi, f}$ be the projection of
$c_\chi$ to the $f$-isotypical component for the [Hecke endomorphisms](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md).
Let $\hat h$ be the canonical height on $J$ over $H$, the
[Néron–Tate height](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md), extended to a
Hermitian form on $J(H) \otimes \mathbb{C}$. Then

$$
L'(f, \chi, 1) = \frac{8\pi^2\, (f, f)}{h\, u^2\, |D|^{1/2}}\, \hat h(c_{\chi, f}),
$$

for the [Rankin $L$-series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/rankin-l-series-of-a-newform-and-an-ideal-class.md)
$L(f, \chi, s)$ and the Petersson product $(f, f)$. Here $8\pi^2 (f, f) = \lVert \omega_f \rVert^2 = \iint_{X_0(N)(\mathbb{C})} \lvert \omega_f \wedge \bar\omega_f \rvert$
with $\omega_f = 2\pi i f(z)\, dz$.

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](galois-and-atkin-lehner-action-on-heegner-points.md), for the Heegner points and the action of $\operatorname{Gal}(H/K)$
- [The Néron–Tate height of an abelian variety over a number field](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md)
- [Rankin $L$-series of a newform and an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/rankin-l-series-of-a-newform-and-an-ideal-class.md)
- [Petersson pairing of cusp forms for Γ₀(N)](../../modular-forms-q-series/modular-forms/petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md)
- [Continuation, functional equation and central vanishing of the Rankin $L$-series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/continuation-and-central-vanishing-of-rankin-l-series.md), for $L'(f, \chi, 1)$
- [Primitive forms of type (k, ε) on Γ₀(N)](../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), with $k = 2$ and $\varepsilon = 1$, for normalized newforms
- [Theta series of an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md)

## Proof depends on

- [Gross–Zagier theorem for Heegner divisors](gross-zagier-theorem-for-heegner-divisors.md)

The rest of its proof is that of the source below: by the invariance of the height pairing under $\operatorname{Gal}(H/K)$,
$\sum_{\mathcal{A}} \chi(\mathcal{A})\, g_{\mathcal{A}} = h^{-1} \sum_{m \ge 1} \langle c_\chi, T_m c_\chi \rangle q^m$; writing $c_\chi$ as a sum
of components on which the $T_m$ act through the coefficients of a basis of newforms and oldforms, the components for
distinct eigenvalues are orthogonal for the height pairing, which leaves the single term $\hat h(c_{\chi, f})\, (f, f)$.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter I, §6, Theorem (6.3) and the remarks after it, p. 230 (the period
  $8\pi^2 (f, f) = \lVert\omega_f\rVert^2$); Chapter V, §1, pp. 307–308.
