# The affine span of the support of a measure

Let $\mu$ be a Borel measure on $\mathbb R^n$ and $A$ the affine span of its support. Then $\mu(\mathbb R^n\setminus A)=0$, and every affine subspace $B$ of $\mathbb R^n$ with $\mu(\mathbb R^n\setminus B)=0$ contains $A$. Thus $A$ is the smallest affine subspace of $\mathbb R^n$ whose complement is $\mu$-null. For $\mu=0$ the support and $A$ are empty.

## Depends on

- [Positive mass in every neighbourhood](positive-mass-in-every-neighbourhood.md): the support of a measure.
- [Affine span of a set](../../../../LinearAlgebra/affine-spaces/affine-subspaces/affine-span-of-a-set.md)
- [A subset closed under scaled differences](../../../../LinearAlgebra/affine-spaces/affine-subspaces/a-subset-closed-under-scaled-differences.md): affine subspaces.

## Proof depends on

- [The support of a measure on a hereditarily Lindelöf space is conull](support-of-a-measure-is-conull.md): the complement of the support is null.
- [A closed conull set contains the support](closed-conull-sets-contain-the-support.md)
- An affine subspace of a finite-dimensional normed space is closed (Mathlib, `AffineSubspace.isClosed_of_finiteDimensional`).

## Expansion

- Formalize the affine span of the support of a measure as the smallest affine subspace with null complement.

## Sources

- The result is derived here.
