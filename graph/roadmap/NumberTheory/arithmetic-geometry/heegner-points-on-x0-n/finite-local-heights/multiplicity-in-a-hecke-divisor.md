# Multiplicity of a Heegner point in a Hecke divisor

Let $N>1$ and let $K$ be an imaginary quadratic field of odd discriminant $D$, prime to $N$ and a square
modulo $4N$. Let $H$ be its Hilbert class field, $x$ a [Heegner point](../galois-and-atkin-lehner-action-on-heegner-points.md)
of discriminant $D$ on $X_0(N)$, and $\sigma\in\operatorname{Gal}(H/K)$ the Artin image of an ideal class
$\mathcal A$ of $K$. Let $m\ge 1$ be prime to $N$.

For $x^\sigma=(\phi:E\to E')$, the Hecke divisor $T_m x^\sigma$ counts one term
$(E/C\to E'/\phi(C))$ for each geometric subgroup $C\subset E$ of order $m$ meeting $\ker\phi$ trivially.
The multiplicity of $x$ in this divisor is

$$
\operatorname{mult}_x(T_m x^\sigma)=r_{\mathcal A}(m),
$$

where $r_{\mathcal A}(m)$ counts integral ideals of norm $m$ in $\mathcal A$.

## Expansion

Supply the complex multiplication identification in III (4.1)–(4.2) and its degree formula. Over the completed
maximal unramified extension of the local integer ring at a finite place of $H$, the Hom module from the
conjugate diagram to the original one is represented by an ideal $\mathfrak a$ in $\mathcal A$; an element
$\alpha\ne 0$ represents a map of degree $\operatorname{Norm}(\alpha)/\operatorname{Norm}(\mathfrak a)$.

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](../galois-and-atkin-lehner-action-on-heegner-points.md), for $x$ and $x^\sigma$
- [Hecke correspondences on the modular curve](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for $T_m$
- [Theta series of an ideal class](../../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md), for $r_{\mathcal A}$

## Proof depends on

- [Homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md)
- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for the action on the CM curves

In III (4.3) the count is modulo target automorphisms. The ideals $(\alpha)\mathfrak a^{-1}$ have class
$\mathcal A^{-1}$; conjugation gives the count in $\mathcal A$.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  I §§2–3, (2.3) and the Heegner hypotheses, p. 227; I §9, p. 232; III §4, (4.1)–(4.2) and Proposition (4.3)
  with its proof, pp. 257–258.
