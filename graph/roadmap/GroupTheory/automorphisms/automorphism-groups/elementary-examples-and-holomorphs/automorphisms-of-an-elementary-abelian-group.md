# Automorphisms of an elementary abelian group

Let $p$ be prime and $n$ a positive integer. Set $V=\mathbb F_p^n$ and take the elementary abelian group $(V,+)$. Its group automorphisms are precisely the invertible $\mathbb F_p$-linear maps $V\to V$. There is a group isomorphism $\operatorname{Aut}(V,+)\cong\mathrm{GL}_n(\mathbb F_p)$, the group of invertible $n\times n$ matrices over $\mathbb F_p$, under which $g\in\mathrm{GL}_n(\mathbb F_p)$ corresponds to the automorphism $v\mapsto gv$.

## Expansion

Statement prerequisites:

- [Automorphism group](../../inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Std Rep](../../../linear-groups/general-linear-groups/std-rep.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

Proof prerequisites:

No proof is written here yet.

See also: [additive maps and scalars modulo an integer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ZMod.lean#L63); [invertible matrices and invertible linear maps on the coordinate module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean#L121).

## Sources

- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01 (2025), Example 3.1(a), p. 43.
- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §3.1.2, second example, p. 70, where the identification with the general linear group is posed as an exercise; §1.2.4, p. 15, for the matrix description.
