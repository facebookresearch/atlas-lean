# The degree of an irreducible projective representation divides the group order

Let $Q$ be a finite group, $k$ an algebraically closed field of characteristic zero and $U$ a nonzero finite-dimensional $k$-vector space. For each $x\in Q$ let $P_x$ be an invertible linear map from $U$ to itself. Suppose $P_1$ is the identity and for each $x,y\in Q$ there is a nonzero scalar $c(x,y)\in k$ such that

$$
P_x P_y = c(x,y) P_{xy}.
$$

If the only subspaces of $U$ invariant under all the $P_x$ are $0$ and $U$, then $\dim_k U$ divides $|Q|$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Submodule](../../../../Algebra/modules/submodule.md), for linear subspaces

## Proof depends on

- [Four criteria for an algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/criteria-for-an-algebraically-closed-field.md), for roots of polynomials of positive degree
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for finiteness of $\{z\in k : z^{\dim_k U}=1\}$
- [Direct product of two groups](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Character of a tensor product of representations](../../../finite-group-representations/characters-of-representations/char-tensor.md)
- [Character criterion for irreducibility](../../../finite-group-representations/characters-of-representations/irreducible-iff-class-inner-product-self.md)
- [Inducing a homomorphism on a quotient group](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)
- [Lagrange's theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md), for the order of a quotient group
- [Dimension of an irreducible representation divides the group order](../../../finite-group-representations/irred-dim-dvd-card.md), for ordinary representations
- [A positive natural number is the product of its recorded prime powers](../../../../NumberTheory/primes-primality/divisibility-factorization/reconstruction-from-prime-power-factors/a-positive-natural-number-is-the-product-of-its.md)

## Expansion

- A finite central extension on which the projective representation lifts to an ordinary irreducible representation.
- Irreducibility of external tensor products of irreducible representations.
- The order of the quotient of a direct power by the central scalar tuples with product one.
- The criterion for divisibility in terms of prime exponents.

## Sources

The main result is derived here.

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LinearMap.GeneralLinearGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/GeneralLinearGroup/Basic.lean#L32), for the convention that the group of linear automorphisms consists of the invertible endomorphisms.
