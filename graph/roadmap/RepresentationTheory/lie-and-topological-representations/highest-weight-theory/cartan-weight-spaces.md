# Weights and weight spaces for a Cartan subalgebra

Let $\mathfrak h$ be a Cartan subalgebra of a finite-dimensional complex semisimple Lie algebra $\mathfrak g$. For a $\mathfrak g$-module $V$ of any dimension and a linear functional $\lambda\in\mathfrak h^*$, the weight space is

$$
V[\lambda]=\{v\in V : h\cdot v=\lambda(h)v\text{ for every }h\in\mathfrak h\}.
$$

Its elements are the vectors of weight $\lambda$. The functional $\lambda$ is called a weight of $V$ only when $V[\lambda]\ne 0$.

## Depends on

- [Cartan's criterion for a zero solvable radical in characteristic zero](../../../Algebra/nonassociative-algebras/semisimplicity-criterion-killing.md)
- [Cartan subalgebra](../../../Algebra/nonassociative-algebras/cartan-subalgebra.md)
- [Lie Module Cat](../the-linear-category-of-lie-modules/lie-module-cat.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md), for the simultaneous eigenspace

## Proof depends on

None.

## Sources

- Pavel Etingof, [*Lie groups and Lie algebras*](https://arxiv.org/pdf/2201.09397v6), arXiv:2201.09397v6 (1 December 2026), §25.1, standing hypotheses on pp. 125–126 and Definition 25.1, p. 126.
- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LieModule.weightSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Basic.lean#L61 "LieModule.weightSpace") gives the ordinary simultaneous eigenspace for a family of scalars on the acting Lie algebra; here the action is restricted to the Cartan subalgebra.
