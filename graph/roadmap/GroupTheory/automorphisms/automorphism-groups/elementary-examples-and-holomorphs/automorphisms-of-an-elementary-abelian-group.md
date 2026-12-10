# Automorphisms of an elementary abelian group

Let $p$ be prime and $n$ a positive integer. View the elementary abelian group of order $p^n$ as the additive group of $V=\mathbb F_p^n$. Its group automorphisms are precisely the invertible $\mathbb F_p$-linear maps $V\to V$. In coordinates this identifies $\operatorname{Aut}(V,+)$ with $\mathrm{GL}_n(\mathbb F_p)$, the group of invertible $n\times n$ matrices over $\mathbb F_p$.

## Depends on

- [Elementary abelian subgroups](../../../extensions-and-cohomology/ranks-in-elementary-abelian-extensions/is-elementary-abelian.md), for elementary abelian groups
- [Automorphism group](../../inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Std Rep](../../../linear-groups/general-linear-groups/std-rep.md), for the matrix action on coordinate vectors
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md), in additive notation: an additive map preserves repeated sums, hence multiplication by a scalar in the prime field

## Remarks

Two ingredients have more general forms in Mathlib: [additive maps preserve scalars modulo an integer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ZMod.lean#L63 "ZMod.map_smul"), and [invertible matrices correspond to invertible linear maps on the coordinate module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean#L121 "Matrix.GeneralLinearGroup.toLin").

## Sources

- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01 (2025), Example 3.1(a), p. 43.
- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §3.1.2, second example, p. 70; §1.2.4, p. 15, for the matrix description.
