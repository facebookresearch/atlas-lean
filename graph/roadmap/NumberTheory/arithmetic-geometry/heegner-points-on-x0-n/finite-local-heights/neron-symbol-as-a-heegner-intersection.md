# Néron's local symbol as an intersection of Heegner sections

Use the [Hecke divisor data](multiplicity-in-a-hecke-divisor.md): $N>1$, $K$ imaginary quadratic of odd
discriminant $D$ prime to $N$ and square modulo $4N$, $H$ its Hilbert class field, $x$ a Heegner point of
discriminant $D$, $\sigma$ the Artin image of $\mathcal A$, and $m\ge 1$ prime to $N$.
Put $c=(x)-(\infty)$ and $d=(x)-(0)$. Let $v\mid p$ be a finite place of $H$, $A_v$ the ring of integers of
$H_v$, $\pi$ a uniformizer, $q_v=\#(A_v/\pi)$ and $W$ the completion of the maximal unramified extension of $A_v$.

Write $\langle a,b\rangle_v$ for Néron's real, continuous, symmetric, biadditive symbol on degree-zero divisors
with disjoint support on $X_0(N)$ over $H_v$. Its normalization is
$\langle a,\operatorname{div}(f)\rangle_v=\log|f(a)|_v$ with $|\pi|_v=q_v^{-1}$.
For $r_{\mathcal A}(m)=0$ one has

$$
\langle c,T_m d^\sigma\rangle_v
=-(\underline x\cdot T_m\underline x^\sigma)\log q_v.
$$

Underlining denotes the section on the integral model over $A_v$; the dot is the arithmetic intersection number
without the logarithmic weight. The intersection may also be computed over $W$.

## Expansion

Separate the regular-model formula III (0.1) from its application. For disjoint degree-zero divisors $a,b$ as
above, take extensions $A,B$ on a regular model over $A_v$. If $A$ has zero intersection with each fibre
component, the formula used is $\langle a,b\rangle_v=-(A\cdot B)\log q_v$. Develop the local intersection
pairing and this characterization, then the preservation of components by the prime-to-level Hecke operators.

## Depends on

- [Multiplicity of a Heegner point in a Hecke divisor](multiplicity-in-a-hecke-divisor.md), for $T_m x^\sigma$ and the disjointness condition
- [The integral moduli model of $X_0(N)$](integral-moduli-model-of-x0-n.md), for the sections and cusps
- [Regular arithmetic surface](../../../../AlgebraicGeometry/arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md), for horizontal and vertical divisors
- [Arakelov intersection pairing](../../../../AlgebraicGeometry/arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md), for the finite intersection multiplicities

## Proof depends on

- [Reduction of Heegner sections at primes dividing the level](reduction-of-heegner-sections-at-the-level.md)

III (3.2)–(3.3) passes to a resolution away from the Heegner sections and cusps. One of the two extended
divisors has intersection zero with every fibre component. Potentially good reduction removes the mixed
cusp terms; $N>1$ separates the two cusps.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  I §4, (4.1), p. 228, and §9, (9.1), p. 232; III, opening notation and (0.1)–(0.2), p. 252; III §3,
  Corollary (3.2), Proposition (3.3) and its proof, pp. 256–257; III §4, first paragraph, p. 257.
