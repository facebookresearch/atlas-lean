# Framed square-zero extensions and cotangent Ext

Let $R\to A$ be a commutative ring map and $M$ an $A$-module. Consider
surjections $q:E\to A$ of commutative $R$-algebras with $(\ker q)^2=0$
and a specified $A$-linear isomorphism $j:\ker q\to M$, using multiplication
by lifts for the $A$-action. How can classes up to isomorphism preserving
$q$ and $j$ be compared with $\operatorname{Ext}^1_A(L_{A/R},M)$?

## Expansion

1. For a polynomial resolution $P\to A$, how can one lift the augmentation
   to $h:P_0\to E$? Does the prescription
   $1\otimes dx\mapsto j(h(d_0x)-h(d_1x))$ for $x\in P_1$ define a map
   from the cotangent complex $C(P)$ to $M[1]$? Is its derived class
   independent of the lift, resolution and representative?
2. With $I=\ker(P_0\to A)$, how do $A$-linear maps $I/I^2\to M$ modulo
   restrictions of $R$-derivations $P_0\to M$ enter an inverse construction?
   Can coefficient pushout of $P_0/I^2\to A$ recover the framed extension?
   What checks establish both inverse laws on classes?
3. How do the split class, Baer addition, coefficient pushout and pullback
   along $A'\to A$ correspond to the operations on derived morphisms,
   with coefficients restricted to $A'$ for pullback?

## Depends on

- [Cotangent homology and derived derivations with coefficients](cotangent-coefficients.md)
- [Framed square-zero extensions](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/framed-square-zero-extension.md)
- [Equivalence classes of framed extensions](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/exalcomm.md)
- [Baer addition](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/exalcomm-add.md)
- [Cotangent maps for commutative squares](cotangent-functoriality.md)
- [Pushout of a framed extension along a coefficient map](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/pushout-2.md)
- [Pullback of framed extension classes](../../conormal-modules-and-cotangent-complexes/framed-extension-derivations-and-algebra-pullbac/exalcomm-pullback.md)
- [The resolution cotangent complex](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-complex.md)

## Proof depends on

- [The independence condition for the lifted-face class](../../../../AlgebraicGeometry/derived-algebraic-geometry/cotangent-complexes/independent.md)
- [The conormal presentation of the first two degrees](cotangent-conormal-truncation.md)
- [The zero Baer class](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/exalcomm-mk-eq-zero-iff-equiv-split.md)
- [The split class and sections](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/class-eq-split-iff-exists-section.md)
- [Linear maps from an augmented cotangent module](../../../../Algebra/not-yet-classified/cotangent/cotangent-hom-equiv-derivation.md)

## Sources

- ATLAS, `CommAlgCat.FramedSquareZeroExtension`, for the framing and kernel action.
- ATLAS, `MathlibExt.AlgebraicGeometry.AffineSquareZeroCotangentClasses.faceDifference`, `NormalizedCochain`, `extensionClass` and `Independent`, for the sign, representative and independence condition, not a classification theorem.
