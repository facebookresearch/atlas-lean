# A bounded scalar kernel for all external powers of a projective action

Let $Q$ be a finite group, $k$ an algebraically closed field of characteristic zero and $U$ a nonzero finite-dimensional $k$-vector space. Write $d=\dim_k U$, $I$ for the identity of $U$ and $\mu_d=\{\zeta\in k^\times:\zeta^d=1\}$. For each $x\in Q$ let $P_x\in\mathrm{GL}(U)$ be a linear automorphism. Suppose $P_1=I$ and

$$
P_xP_y=c(x,y)P_{xy}\qquad(x,y\in Q)
$$

for nonzero scalars $c(x,y)\in k$. Assume the only subspaces invariant under every $P_x$ are $0$ and $U$.

There are nonzero scalars $a_x$ with $a_1=1$ such that $A_x=a_xP_x$ has determinant one for each $x$. With these choices the pairs

$$
H=\{(x,\zeta A_x):x\in Q,\ \zeta\in\mu_d\}
\subseteq Q\times\mathrm{GL}(U)
$$

form a subgroup. Projection to $Q$ is a central extension with kernel $\{(1,\zeta I):\zeta\in\mu_d\}$ of order $d$. There is no faithfulness assumption on the projective action.

For every integer $m\geq 1$ put

$$
K_m=\left\{\bigl((1,\zeta_i I)\bigr)_{i=1}^m:\zeta_i\in\mu_d,\ \prod_{i=1}^m\zeta_i=1\right\}.
$$

This is a central subgroup of $H^m$ of order $d^{m-1}$. The induced projection $H^m/K_m\to Q^m$ has central kernel of order $d$, so $|H^m/K_m|=d|Q|^m$. The external tensor action

$$
\bigl((x_i,B_i)\bigr)_{i=1}^m\longmapsto B_1\otimes\cdots\otimes B_m
$$

of $H^m$ on the tensor power $U^{\otimes m}$ over $k$ descends to an irreducible ordinary representation of $H^m/K_m$ of dimension $d^m$. In particular $K_1$ is trivial. If $d=1$, the induced projection to $Q^m$ is an isomorphism for every $m$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Submodule](../../../../Algebra/modules/submodule.md), for linear subspaces
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [The subgroup cut out by a power equation](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/roots-of-unity-in-commutative-monoids/the-subgroup-cut-out-by-a-power-equation.md)
- [Direct product of two groups](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Central extension](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [A module and its monoid action](../../bundled-linear-representations-of-a-monoid/a-module-and-its-monoid-action.md)
- [Tensor product of semilinear maps](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/tensor-product-of-semilinear-maps.md)

## Proof depends on

- [Four criteria for an algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/criteria-for-an-algebraically-closed-field.md), for splitting and the choice of scalars
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Character of a tensor product of representations](../../../finite-group-representations/characters-of-representations/char-tensor.md)
- [Character criterion for irreducibility](../../../finite-group-representations/characters-of-representations/irreducible-iff-class-inner-product-self.md)
- [Inducing a homomorphism on a quotient group](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)
- [Lagrange's theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md), for the order of the quotient

## Expansion

Distinguish the kernel of projection to $Q^m$ from the kernel of the representation. Test irreducibility for the action of the direct product, not the diagonal action.

## Sources

The central extension and the assertion about its external powers are derived here.

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LinearMap.GeneralLinearGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/GeneralLinearGroup/Basic.lean#L32), for the convention that the group of linear automorphisms consists of the invertible endomorphisms.
