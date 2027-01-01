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

- First compare the statement with Proposition (6.1), in particular how its hypotheses give the diagrams over $W$ that
  represent the two sections, since the right side counts homomorphisms between the reductions of such diagrams.
- State and prove the moduli input of III §6 for the rigid cover: for an integer $M\ge3$ prime to $N$ and to the residue
  characteristic, the cyclic isogenies of degree $N$ of elliptic curves with a full level-$M$ structure on the source
  are classified, over $W$, by a regular scheme that is finite over the noncuspidal part of the integral model, and the
  noncuspidal part is its quotient by the action of $\operatorname{GL}_2(\mathbb Z/M\mathbb Z)/\{\pm1\}$, which has generic
  degree equal to the order of this group.

For sections that are represented by diagrams over $W$, the pages under Proof depends on reduce the formula to this
input at every regular noncuspidal point. The universal deformation calculation then needs no separate treatment when
the only automorphisms on reduction are $\pm1$.

## Depends on

- [The integral moduli model of $X_0(N)$](integral-moduli-model-of-x0-n.md)
- [Homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md), for the degree-one maps
- [Arakelov intersection pairing](../../../../AlgebraicGeometry/arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md), for the local intersection length, without a logarithmic weight
- [Hilbert class field of a number field](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/is-hilbert-class-field.md)

## Proof depends on

- [The intersection of two sections counts the congruences between them](congruence-count-for-two-sections.md)
- [Isomorphisms of isogeny diagrams counted by full level structures](isomorphisms-of-diagrams-and-full-level-structures.md), over $W/\pi^n$
- [Congruences between sections pulled back along a finite group quotient](congruences-of-sections-under-a-finite-quotient.md), for the projection formula along the cover
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for the étale group schemes of $M$-torsion over $W$

The rigid cover described under Expansion is the remaining input to III (6.1)–(6.2).

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  III, p. 252 for $W$; III §2, (2.1), pp. 255–256; III §4, notation after (4.5), p. 258; III §6,
  Proposition (6.1) and proof including (6.2), pp. 259–260.
