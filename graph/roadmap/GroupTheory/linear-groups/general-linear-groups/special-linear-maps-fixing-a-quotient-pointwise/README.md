# Special linear maps fixing a quotient pointwise

Let $K$ be a field, $I$ a finite index set with decidable equality, and $L$ a linear subspace of $K^I$. The subgroup attached to $L$ consists of the matrices $A$ of determinant one over $K$, indexed by $I$, for which $Aw-w\in L$ for every $w\in K^I$. The definition allows any $L$, not just a line. The subgroup uses matrix multiplication and inversion, with the identity matrix as its identity.

## Idea

When $L$ is a line, all displacements are along that line, and the matrices in this subgroup commute. In dimension two their projective images give the abelian subgroups used in Iwasawa’s simplicity argument for $\mathrm{PSL}_2(K)$.

Sources:

- Mathlib, [commutativity for a line](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Projectivization/PSL/Stabilizer.lean#L141 "Matrix.SpecialLinearGroup.lineStab_isMulCommutative_of_span").
- Mathlib, [the family indexed by projective lines](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Projectivization/PSL/PSL2.lean#L85 "PSL2.Iwasawa").

## Statements

- [Determinant-one matrices acting trivially modulo a subspace](displacements-in-a-subspace.md) — `Matrix.SpecialLinearGroup.lineStab`.
- [The two coordinate-line subgroups generate the special linear group in degree two](coordinate-lines-generate.md) — specializes the construction to two coordinate lines and shows that their subgroups together generate $\mathrm{SL}_2(K)$.
