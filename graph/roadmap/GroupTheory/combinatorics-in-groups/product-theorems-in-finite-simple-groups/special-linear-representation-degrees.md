# Representation degrees and fixed spaces for finite special linear groups

Let $F$ be a finite field of order $q$, and let $n\ge 2$ and $d\ge 1$ be integers.
Let $G$ be either the group $\mathrm{SL}_n(F)$ of $n\times n$ matrices over $F$ of determinant one
or its quotient $\mathrm{PSL}_n(F)$ by its center. Let $U$ be the subgroup of $G$ given by the
following matrices or their images in the quotient, where $I_{n-1}$ is the identity matrix:

$$
\begin{pmatrix} 1 & x \\ 0 & I_{n-1} \end{pmatrix}
\qquad (x\in F^{1\times(n-1)}).
$$

Define

$$
b(n,q)=\begin{cases}
(q-1)/\gcd(2,q-1) & n=2,\\
q^{n-1}-1 & n\ge 3.
\end{cases}
$$

Write $\mathrm{GL}_d(\mathbb C)$ for the group of invertible complex $d\times d$ matrices and
$\mathrm{PGL}_d(\mathbb C)$ for its quotient by the nonzero scalar matrices. A homomorphism is
nontrivial if some element has nonidentity image.

- For a nontrivial homomorphism $\rho:G\to\mathrm{GL}_d(\mathbb C)$, let $f$ be the complex
  dimension of the subspace of $\mathbb C^d$ fixed pointwise by $\rho(U)$. Then $d\ge b(n,q)+f$.
- For a nontrivial homomorphism $\pi:G\to\mathrm{PGL}_d(\mathbb C)$, let $z$ be the complex
  dimension of the space of all complex $d\times d$ matrices commuting with every matrix
  representing an element of $\pi(U)$. Then $d^2\ge b(n,q)+z\ge b(n,q)+1$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finite types](../../../SetTheory/finite-sets/finite-and-infinite-types/finite-and-infinite-types.md)
- [Finite cardinality](../../../SetTheory/finite-sets/group-order.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Projective special linear group](../../orders-and-spectra/element-orders-of-extensions-of-projective-linea/psl.md)
- [Group homomorphism](../../semigroups-and-monoids/group-homomorphism.md)
- [Projective linear group](../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)
- [Fixed points of an action](../../permutation-groups/group-actions/fixed-points-of-an-action.md)
- [Dimension of a finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Generation by elementary transvections](../../linear-groups/generation-of-the-special-linear-group-by-elemen/generation-of-special-linear-groups-by-transvections.md)
- [Restriction to a subgroup](../../../RepresentationTheory/representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/restriction-to-a-subgroup.md)
- [Maschke's theorem](../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md)
- [One-dimensionality of simple representations of commutative monoids](../../../RepresentationTheory/finite-group-representations/representations-of-finite-abelian-groups/finrank-eq-one-of-is-mul-commutative.md)
- [Duality for finite abelian groups](../../abelian-groups/dual-groups-of-finite-abelian-groups/finite-abelian-dual-iso.md)
- [Conjugate representation](../../../RepresentationTheory/representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/conjugate-representation.md)
- [Cyclicity of the multiplicative group of a finite field](../../group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)
- [Center of the general linear group](../../linear-groups/general-linear-groups/centers-and-orders/general-linear-center.md)

## Expansion

Remaining inputs: the character orbits of the line stabilizer on the dual of its unipotent radical,
and the faithful conjugation action of the projective linear group on the matrix algebra.

## Sources

The bounds are derived here. For the matrix group conventions only: the Mathlib Community,
*mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
[`Matrix.SpecialLinearGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L70),
[`Matrix.ProjectiveSpecialLinearGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean#L36),
[`Matrix.GeneralLinearGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean#L43) and
[`Matrix.ProjGenLinGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Projective.lean#L40).
For the two subspace definitions at the same revision:
[`Representation.invariants`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Invariants.lean#L73) and
[`Subalgebra.centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean#L970).
