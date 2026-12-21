# Normal subgroups of finite index

For a group $G$, a finite-index normal subgroup is a subgroup $N\subseteq G$ that is invariant under conjugation by every element of $G$ and has finitely many left cosets in $G$. Its carrier is $N$ with the group operations inherited from $G$: the product of $x,y\in N$ is $xy$, the inverse of $x$ is $x^{-1}$, and the identity is $1_G$.

## Idea

The even integers form a normal subgroup of the additive integers with two cosets. Both cosets are infinite: what the index counts is the number of cosets, not their size.

## Statements

- [A normal subgroup with finitely many cosets](a-normal-subgroup-with-finitely-many-cosets.md) — `FiniteIndexNormalSubgroup`.
- [Pulling back a finite-index normal subgroup](pulling-back-a-finite-index-normal-subgroup.md) — constructs another subgroup of this kind by pulling one back along a homomorphism.

## In Mathlib

- [An index bound for the normal core](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/IndexNormal.lean#L100 "Subgroup.index_normalCore_le_factorial_index")
