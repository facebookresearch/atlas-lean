# Archimedean local heights of Heegner divisors

Let $N > 1$, let $K$ be an imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo
$4N$, let $H$ be its Hilbert class field, and let $x$ be a
[Heegner point of discriminant $D$](galois-and-atkin-lehner-action-on-heegner-points.md) on $X_0(N)$. Put
$c = (x) - (\infty)$ and $d = (x) - (0)$, let $\sigma \in \operatorname{Gal}(H/K)$ correspond to the ideal class $\mathcal{A}$, and
let $T_m$ be the [Hecke correspondences](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md).
For $m \ge 1$ prime to $N$, Gross and Zagier compute the sum, over the archimedean places $v$ of $H$, of Néron's local
symbols $\langle c, T_m d^\sigma \rangle_v$: Chapter II, Proposition (4.2) when $r_{\mathcal{A}}(m) = 0$, and Proposition (5.8)
in general (with the local symbol extended as in Chapter II, §5, when the divisors meet). The result is a limit, as
$s \to 1$, of a series over $n \ge 1$ involving $r_{\mathcal{A}}(m|D| + nN)$ and the Legendre functions of the second kind
$Q_{s-1}(1 + 2nN/(m|D|))$, regularised by a term in $\sigma_1(m)/(s-1)$, plus explicit terms in
$\sigma_1(m)$ and $r_{\mathcal{A}}(m)$; Chapter V, §1, p. 307, rewrites it using Chapter IV, Proposition (4.6).

## Expansion

This node is still to be broken down. A good expansion follows Gross and Zagier, Chapter II, with these inputs, none of
which has a page yet and which stay cited inputs here:

- Néron's local symbol and its archimedean description by a Green's function on $X_0(N)(\mathbb{C})$
  (Chapter I, §4, (4.1); Chapter II, §2);
- the Green's function $G_{N,s}$ for $\Gamma_0(N)\backslash\mathfrak{H}^*$ with the cusps $\infty$ and $0$ marked, built from
  Legendre functions (Chapter II, §2);
- its evaluation at pairs of Heegner points, through the quadratic forms attached to them (Chapter II, §§1 and 3,
  (1.3)–(1.4));
- the final formula when $r_{\mathcal{A}}(m) = 0$ and its modification otherwise (Chapter II, §§4 and 5).

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](galois-and-atkin-lehner-action-on-heegner-points.md), for the Heegner points of discriminant $D$ and the action of $\operatorname{Gal}(H/K)$
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for the $T_m$
- [Theta series of an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md), for $r_{\mathcal{A}}$

## Proof depends on

The proof is that of the source below, as the Expansion describes.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter II, §§1–5, pp. 233–252, with Propositions (4.2) and (5.8); Chapter I,
  §4, p. 228, and §9, p. 232; Chapter V, §1, p. 307.
