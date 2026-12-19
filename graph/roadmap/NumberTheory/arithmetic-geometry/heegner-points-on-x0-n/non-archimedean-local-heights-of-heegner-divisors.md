# Non-archimedean local heights of Heegner divisors

Let $N > 1$, let $K$ be an imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo
$4N$, let $H$ be its Hilbert class field, and let $x$ be a
[Heegner point of discriminant $D$](galois-and-atkin-lehner-action-on-heegner-points.md) on $X_0(N)$. Put
$c = (x) - (\infty)$ and $d = (x) - (0)$, let $\sigma \in \operatorname{Gal}(H/K)$ correspond to the ideal class $\mathcal{A}$, and
let $T_m$ be the [Hecke correspondences](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md).
For $m \ge 1$ prime to $N$, Gross and Zagier compute, for each rational prime $p$, the sum over the places $v \mid p$ of $H$
of Néron's local symbols $\langle c, T_m d^\sigma \rangle_v$ (Chapter III, Propositions (9.2), (9.7) and (9.11)); summed over
all $p$, the finite part equals $-u^2$ times a finite sum over $0 < n < m|D|/N$ of $r_{\mathcal{A}}(m|D| - nN)$ weighted by an
arithmetic function of $n$ given there, plus a term in $r_{\mathcal{A}}(m)$ and $\log(N/m)$ (Chapter V, §1, p. 307, using
Chapter IV, Proposition (4.6)).

## Expansion

This node is still to be broken down. A good expansion follows Gross and Zagier, Chapter III, with these inputs, none of
which has a page yet and which stay cited inputs here:

- Néron's local symbol at a finite place as an intersection product on a regular model (Chapter III, §3);
- the model of $X_0(N)$ over $\mathbb{Z}$ and the moduli description of its points (Chapter III, §§1–2);
- an intersection formula and the divisor $T_m x^\sigma$ (Chapter III, §§4–5);
- deformations of the Heegner points and their intersections, computed through quaternion algebras (Chapter III,
  §§6–7 and 9), with the modifications when $r_{\mathcal{A}}(m) \ne 0$ (§8).

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](galois-and-atkin-lehner-action-on-heegner-points.md), for the Heegner points of discriminant $D$ and the action of $\operatorname{Gal}(H/K)$
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for the $T_m$
- [Theta series of an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md), for $r_{\mathcal{A}}$ and $u$

## Proof depends on

The proof is that of the source below, as the Expansion describes.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter III, §§1–9, pp. 252–267, with Propositions (9.2), (9.7) and (9.11);
  Chapter I, §9, p. 232; Chapter V, §1, p. 307.
