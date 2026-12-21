# Heights of Heegner divisors are Rankin coefficients

Let $N > 1$, let $K$ be an imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo
$4N$, with $u$ as for the [theta series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md),
let $H$ be its Hilbert class field, $J$ the Jacobian of $X_0(N)$, and $x$ a
[Heegner point of discriminant $D$](galois-and-atkin-lehner-action-on-heegner-points.md). Let $c \in J(H)$ be the class of
$(x) - (\infty)$, let $\sigma \in \operatorname{Gal}(H/K)$ correspond to the ideal class $\mathcal{A}$, and let
$\langle \cdot, \cdot \rangle$ be the [Néron–Tate height pairing](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
on $J$ over $H$. Then for every $m \ge 1$ prime to $N$,

$$
\langle c, T_m c^\sigma \rangle = u^2\, a_{m, \mathcal{A}},
$$

where $T_m$ are the [Hecke endomorphisms](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md)
and $a_{m, \mathcal{A}}$ is the $m$-th Fourier coefficient of the cusp form $\Phi_{\mathcal{A}}$ of
[holomorphic projection](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/holomorphic-projection-and-the-derivative-of-rankin-l-series.md).

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](galois-and-atkin-lehner-action-on-heegner-points.md), for the Heegner points and the action of $\operatorname{Gal}(H/K)$
- [The Néron–Tate height of an abelian variety over a number field](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md)
- [Holomorphic projection and the derivative of the Rankin $L$-series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/holomorphic-projection-and-the-derivative-of-rankin-l-series.md), for $a_{m, \mathcal{A}}$
- [Theta series of an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md)

## Proof depends on

- [Archimedean local heights of Heegner divisors](archimedean-local-heights-of-heegner-divisors.md)
- [Non-archimedean local heights of Heegner divisors](non-archimedean-local-heights-of-heegner-divisors.md)
- [Holomorphic projection and the derivative of the Rankin $L$-series](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/holomorphic-projection-and-the-derivative-of-rankin-l-series.md), for the formula for $a_{m, \mathcal{A}}$

The rest of its proof is that of the source below: the cuspidal divisor $(0) - (\infty)$ has finite order in $J$
(Manin–Drinfeld, as Gross and Zagier cite it), so $\langle c, T_m c^\sigma \rangle = \langle c, T_m d^\sigma \rangle$ with
$d = (x) - (0)$; this global pairing is the sum of Néron's local symbols over all places of $H$ (Chapter I, (4.2)); adding
the two local computations gives $u^2 a_{m, \mathcal{A}}$.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter I, §9, (9.3), p. 233; Chapter V, §1, pp. 306–307 (the identity, after
  the two displayed sums of local symbols); Chapter I, §4, (4.1)–(4.3), p. 228.
