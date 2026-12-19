# Continuation, functional equation and central vanishing of the Rankin $L$-series

Let $N > 1$ and let $K$ be an imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo
$4N$ (equivalently, every prime factor of $N$ splits in $K$). For every $f$ in the space spanned by the newforms of
weight $2$ on $\Gamma_0(N)$ and every ideal class $\mathcal{A}$ of $K$, the
[Rankin $L$-series](rankin-l-series-of-a-newform-and-an-ideal-class.md) $L_{\mathcal{A}}(f, s)$ continues analytically to an
entire function, satisfies a functional equation under $s \mapsto 2 - s$, and vanishes at $s = 1$; so does
$L(f, \chi, s)$ for a normalized Hecke eigenform $f$ and a character $\chi$ of the class group.

## Expansion

This node is still to be broken down. A good expansion follows Gross and Zagier, Chapter IV, with these inputs, none of
which has a page yet:

- Rankin's identity (Chapter IV, §1, Proposition (1.2)): $L_{\mathcal{A}}(f, s)$ as the Petersson product of $f$ with the
  trace to $\Gamma_0(N)$ of the product of the [theta series](theta-series-of-an-ideal-class.md) $\theta_{\mathcal{A}}$ and a
  non-holomorphic Eisenstein series of weight $1$ with character $\varepsilon$;
- the Fourier coefficients of that Eisenstein series (Chapter IV, §3, Propositions (3.2) and (3.3));
- the functional equation of the Dirichlet $L$-function $L(s, \varepsilon)$, from which the functional equation of
  $L_{\mathcal{A}}(f, s)$ follows (Chapter IV, §4, (4.1)–(4.3)), with sign $-\varepsilon(N)$ in (4.1); here every prime factor
  of $N$ splits, so $\varepsilon(N) = 1$ and the function vanishes at the centre (Chapter IV, §4, the paragraph before
  Proposition (4.4)).

The unfolding is that of Rankin's method, as in the existing
[Rankin unfolding identity on Γ₀(N)](../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-the-rankin-selberg-continuation/rankin-unfolding-identity.md),
which takes two cusp forms of the same weight and character and so does not apply as it stands.

## Depends on

- [Rankin $L$-series of a newform and an ideal class](rankin-l-series-of-a-newform-and-an-ideal-class.md)
- [Primitive forms of type (k, ε) on Γ₀(N)](../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), with $k = 2$ and $\varepsilon = 1$, for the newforms

## Proof depends on

The proof is that of the source below, as the Expansion describes.

- [Theta series of an ideal class](theta-series-of-an-ideal-class.md)

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter I, §5, Proposition (5.5), p. 229, under the standing assumptions of §3,
  p. 227; Chapter IV, §§1, 3 and 4, pp. 270–288.
