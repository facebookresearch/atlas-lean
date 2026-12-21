# Gross–Zagier theorem for Heegner divisors

Let $N > 1$, let $K$ be an imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo
$4N$, with $u$ as for the [theta series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md),
let $H$ be its Hilbert class field, $J$ the Jacobian of $X_0(N)$, and $x$ a
[Heegner point of discriminant $D$](galois-and-atkin-lehner-action-on-heegner-points.md). Let $c \in J(H)$ be the class of
$(x) - (\infty)$, let $\sigma \in \operatorname{Gal}(H/K)$ correspond to the ideal class $\mathcal{A}$, and let
$\langle \cdot, \cdot \rangle$ be the [Néron–Tate height pairing](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
on $J$ over $H$. Then

$$
g_{\mathcal{A}}(z) = \sum_{m \ge 1} \langle c, T_m c^\sigma \rangle\, e^{2\pi i m z}
$$

is a cusp form of weight $2$ on $\Gamma_0(N)$, and for every $f$ in the space spanned by the newforms of weight $2$ and level
$N$,

$$
(f, g_{\mathcal{A}}) = \frac{u^2\, |D|^{1/2}}{8\pi^2}\, L'_{\mathcal{A}}(f, 1),
$$

where $(\cdot, \cdot)$ is the Petersson product of
[holomorphic projection](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/holomorphic-projection-and-the-derivative-of-rankin-l-series.md)
and $L_{\mathcal{A}}(f, s)$ is the [Rankin $L$-series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/rankin-l-series-of-a-newform-and-an-ideal-class.md),
continued to $s = 1$.

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](galois-and-atkin-lehner-action-on-heegner-points.md), for the Heegner points and the action of $\operatorname{Gal}(H/K)$
- [The Néron–Tate height of an abelian variety over a number field](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for the $T_m$
- [Rankin $L$-series of a newform and an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/rankin-l-series-of-a-newform-and-an-ideal-class.md)
- [Petersson pairing of cusp forms for Γ₀(N)](../../modular-forms-q-series/modular-forms/petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md)
- [Continuation, functional equation and central vanishing of the Rankin $L$-series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/continuation-and-central-vanishing-of-rankin-l-series.md), for $L'_{\mathcal{A}}(f, 1)$
- [Primitive forms of type (k, ε) on Γ₀(N)](../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), with $k = 2$ and $\varepsilon = 1$, for the newforms
- [Theta series of an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md)

## Proof depends on

- [The Hecke algebra of $J_0(N)$ and weight-two cusp forms](../../modular-forms-q-series/hecke-operators/hecke-algebra-pairing-with-weight-two-cusp-forms.md), for $g_{\mathcal{A}}$ being a cusp form
- [Heights of Heegner divisors are Rankin coefficients](heights-of-heegner-divisors-are-rankin-coefficients.md), by which $g_{\mathcal{A}}$ and $u^2 \Phi_{\mathcal{A}}$ differ by an oldform
- [Holomorphic projection and the derivative of the Rankin $L$-series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/holomorphic-projection-and-the-derivative-of-rankin-l-series.md), for $L'_{\mathcal{A}}(f, 1)$ in terms of $(f, \Phi_{\mathcal{A}})$

An oldform is orthogonal to the newforms, so $(f, g_{\mathcal{A}}) = u^2 (f, \Phi_{\mathcal{A}})$.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter I, §6, Theorem (6.1), p. 230, with the notation of §§3–5; Chapter V, §1,
  pp. 306–307; Chapter I, §9, pp. 232–233.
