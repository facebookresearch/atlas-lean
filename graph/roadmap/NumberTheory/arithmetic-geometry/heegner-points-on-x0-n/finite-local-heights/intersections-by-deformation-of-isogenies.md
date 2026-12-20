# Intersections of sections by deformation of isogenies

Let $N>1$, let $K$ be imaginary quadratic of odd discriminant $D$ prime to $N$ and square modulo $4N$,
and let $H$ be its Hilbert class field. At a finite place $v$ of $H$, let $W$ be the completion of the maximal
unramified extension of $\mathcal O_{H_v}$, with uniformizer $\pi$. On the
[integral model of $X_0(N)$](integral-moduli-model-of-x0-n.md) over $W$, let $X,Y$ be two sections meeting properly and reducing
to regular, noncuspidal points of the special fibre. For $n,m\ge1$ write

$$
h_n(Y,X;m)=\tfrac12\#\operatorname{Hom}_{W/\pi^n}(Y,X)_{\deg m},
$$

using the reductions of the cyclic isogeny diagrams modulo $\pi^n$. Then the intersection number is

$$
(Y\cdot X)=\sum_{n\ge1} h_n(Y,X;1).
$$

The count on the right uses isomorphisms of diagrams, not just equality of points on the coarse curve.

## Expansion

Separate the universal deformation calculation when the only automorphisms on reduction are $\pm1$ from
the passage to a rigid cover in the presence of more automorphisms. For the latter, III §6 uses a full auxiliary
level at least $3$, prime to $N$ and the residue characteristic, and sums over the pullback of $X$.

## Depends on

- [The integral moduli model of $X_0(N)$](integral-moduli-model-of-x0-n.md)
- [Homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md), for the degree-one maps
- [Arakelov intersection pairing](../../../../AlgebraicGeometry/arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md), for the local intersection length, without a logarithmic weight
- [Hilbert class field of a number field](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/is-hilbert-class-field.md)

## Proof depends on

The deformation space and the intersection projection formula for the finite cover are the inputs to III (6.1)–(6.2).

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  III, p. 252 for $W$; III §2, (2.1), pp. 255–256; III §4, notation after (4.5), p. 258; III §6,
  Proposition (6.1) and proof including (6.2), pp. 259–260.
