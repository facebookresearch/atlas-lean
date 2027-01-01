# The assembly criterion for dualizability

Let $\mathcal C$ be a closed symmetric monoidal category with unit $I$ and
symmetry $\beta$. Write $F(X,-)$ for the right adjoint of $-\otimes X$.
For an object $X$, put $DX=F(X,I)$ and let $e:DX\otimes X\to I$ be the
evaluation. For each object $Y$, let $a_Y:Y\otimes DX\to F(X,Y)$ be the
transpose of

$$
(Y\otimes DX)\otimes X\cong Y\otimes(DX\otimes X)
\xrightarrow{1_Y\otimes e}Y\otimes I\cong Y.
$$

The following conditions are equivalent:

1. $X$ has a right dual: it forms an exact pairing with some object $Z$,
   with evaluation $Z\otimes X\to I$.
2. The assembly map $a_Y$ is an isomorphism for every $Y$.
3. The transpose $u:I\to F(X,X)$ of the left unitor $I\otimes X\to X$
   factors as $a_X\circ c$ for some $c:I\to X\otimes DX$.

When these conditions hold, every such $c$ is a coevaluation for $e$,
and the transpose $X\to D(DX)$ of $e\circ\beta_{X,DX}$ is an isomorphism.

## Depends on

- [Braiding a monoidal category](../../../../CategoryTheory/monoidal-categories/braided-and-symmetric-monoidal-categories/braiding-a-monoidal-category/statement.md): the braiding, here symmetric.
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md): the internal Hom.
- [Right tensor and internal Hom adjunction](../../../homotopical-algebra/tensor-quillen-adjunctions-from-pushout-products/tensor-right-ihom-adjunction.md): transposition for $-\otimes X$.
- [Exact pairings of objects](../../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/exact-pairings-of-objects/statement.md): the two triangle identities.

## Proof depends on

- [The tensor adjunction of an exact pairing](tensor-adjunction-of-an-exact-pairing.md): the right adjoint $-\otimes Z$.
- [Representing objects are unique up to isomorphism](../../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/uniqueness-of-representing-objects.md): the comparison between two representations of the same functor.
- [Reversing an exact pairing by a braiding](reversing-an-exact-pairing.md): the pairing with evaluation $e\circ\beta_{X,DX}$.
- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md): naturality of transposition and the inverse bijection in terms of the counit.
- [Monoidal structures on categories](../../../../CategoryTheory/monoidal-categories/monoidal-structures-on-categories/statement.md): interchange of morphisms acting on separate tensor factors.

## Sources

- Mathlib, [`CategoryTheory.ExactPairing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Rigid/Basic.lean#L77-L90) and [`CategoryTheory.MonoidalClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L39-L47), for the pairing and internal Hom conventions only.
- For the assembly criterion, its coevaluation-lift form and biduality: [M. Hovey, J. H. Palmieri and N. P. Strickland, *Axiomatic Stable Homotopy Theory* (Appendix A.2)][hovey1997axiomatic] (not read; unverified).
