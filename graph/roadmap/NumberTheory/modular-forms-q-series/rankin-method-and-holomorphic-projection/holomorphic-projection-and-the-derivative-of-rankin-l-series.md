# Holomorphic projection and the derivative of the Rankin $L$-series

Let $N \ge 1$ and let $K$ be an imaginary quadratic field of odd discriminant $D$ with class number $h$, $u$ as for the
[theta series](theta-series-of-an-ideal-class.md), and quadratic character $\varepsilon$, with $\varepsilon(N) = 1$. Let
$\mathcal{A}$ be an ideal class of $K$, and let $(f, g) = \iint_{\Gamma_0(N) \backslash \mathfrak{H}} f(z)\, \overline{g(z)}\, dx\, dy$
be the [Petersson product](../modular-forms/petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md) of weight-two cusp forms on $\Gamma_0(N)$.
Then there is a cusp form $\Phi_{\mathcal{A}}(z) = \sum_{m \ge 1} a_{m, \mathcal{A}}\, e^{2\pi i m z}$ of weight $2$ on
$\Gamma_0(N)$ such that, for every $f$ in the space spanned by the newforms of weight $2$ and level $N$,

$$
L_{\mathcal{A}}(f, 1) = 0, \qquad L'_{\mathcal{A}}(f, 1) = \frac{8\pi^2}{|D|^{1/2}}\, (f, \Phi_{\mathcal{A}}),
$$

for the [Rankin $L$-series](rankin-l-series-of-a-newform-and-an-ideal-class.md) $L_{\mathcal{A}}(f, s)$, and whose coefficients
$a_{m, \mathcal{A}}$ for $m$ prime to $N$ are given by the explicit formula of Gross and Zagier, Chapter IV, Theorem (6.9) (ii):
a finite sum, over $1 \le n \le m|D|/N$, of the values $r_{\mathcal{A}}(m|D| - nN)$ times an arithmetic function of $n$ defined there,
a limit of a series in Legendre functions of the second kind, and terms in $r_{\mathcal{A}}(m)$ and the divisor sum
$\sigma_1(m)$. The first property
determines $\Phi_{\mathcal{A}}$ up to the addition of an oldform.

## Expansion

This node is still to be broken down. A good expansion follows Gross and Zagier, Chapter IV, with these inputs, none of
which has a page yet:

- Rankin's identity for $L_{\mathcal{A}}(f, s)$ (Chapter IV, §1, Proposition (1.2)) and the trace to $\Gamma_0(N)$ of the
  product of $\theta_{\mathcal{A}}$ with a non-holomorphic Eisenstein series of weight $1$ (§2);
- the Fourier expansions of that trace (§3, Propositions (3.2) and (3.3));
- holomorphic projection, which replaces the non-holomorphic trace by a holomorphic cusp form with the same Petersson
  products with cusp forms (§5);
- the case of weight $2$, $k = 1$, at the centre (§6), ending with Theorem (6.9).

The existence of some cusp form with the first property follows from the nondegeneracy of the Petersson product on the
space of newforms (Chapter I, §9, after (9.2)).

## Depends on

- [Theta series of an ideal class](theta-series-of-an-ideal-class.md)
- [Rankin $L$-series of a newform and an ideal class](rankin-l-series-of-a-newform-and-an-ideal-class.md)
- [Petersson pairing of cusp forms for Γ₀(N)](../modular-forms/petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md)
- [Primitive forms of type (k, ε) on Γ₀(N)](../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), with $k = 2$ and $\varepsilon = 1$, for the newforms and oldforms
- [Quadratic Dirichlet character of a fundamental discriminant](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md), for the character $\varepsilon$ of $K$.
- [Cusp form](../modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for the weight-two form $\Phi_{\mathcal A}$ on $\Gamma_0(N)$.
- [Divisor sum at exponent one](../../arithmetic-functions/divisor-totient-functions/the-sum-of-divisors-function/divisor-power-sums/divisor-sum-at-exponent-one.md), for $\sigma_1(m)$ in the coefficient formula.

## Proof depends on

- [Continuation, functional equation and central vanishing of the Rankin $L$-series](continuation-and-central-vanishing-of-rankin-l-series.md), for the continuation of $L_{\mathcal{A}}(f, s)$ to $s = 1$

The rest of its proof is that of the source below, as the Expansion describes.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter IV, Theorem (6.9), p. 305, and §§1–6, pp. 267–305; Chapter I, §9, (9.2),
  pp. 232–233; the Petersson product (5.1), p. 229.
