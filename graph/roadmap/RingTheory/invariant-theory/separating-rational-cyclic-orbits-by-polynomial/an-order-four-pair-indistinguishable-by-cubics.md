# Two rational cyclic orbits of order-four shifts require degree four

Let $C_4$ act on $\mathbb Q^4$ by cyclic rotation of its four coordinates. The vectors

$$v=(3,4,-3,-4),\qquad w=(5,0,-5,0)$$

belong to distinct orbits. Nevertheless $f(v)=f(w)$ for every $f\in\mathbb Q[x_1,x_2,x_3,x_4]^{C_4}$ of total degree at most three. The invariant $x_1^4+x_2^4+x_3^4+x_4^4$ takes the values $674$ and $1250$, respectively.

The separating Noether number $\beta_{\mathrm{sep}}^{\mathbb Q}(C_4)$ is four: four is the maximum, over finite-dimensional rational representations of $C_4$, of the least degree sufficient to separate all distinct orbits. The displayed pair realizes the obstruction already in the regular representation.

## Depends on

- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), for a representation as a homomorphism to linear endomorphisms; here the field is $\mathbb Q$.
- [Cyclic Permutation](../../../RepresentationTheory/representations-of-groups/permutation-and-regular-representations/cyclic-permutation.md), with trivial action on the scalar values: a generator cyclically shifts the function coordinates.
- [Regular functions](../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/regular-function.md), for the coordinate polynomials in a basis.
- [Evaluation of a regular function at a point](../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)
- [Invariant polynomial of a matrix group](../finiteness-of-rings-of-invariants/is-invariant.md), for the invariance condition under linear substitutions; its page uses complex coefficients, whereas the separating polynomials here have rational coefficients.
- [Separating degrees for cyclic groups of prime order over the rationals](prime-order-cyclic-groups.md), for the definition of the group-level separating degree, not its prime-order value.

## Proof depends on

- [Regular functions](../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/regular-function.md), for monomials in the four coordinate functions.
- [Evaluation of a regular function at a point](../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md), to evaluate orbit sums at the two specified vectors.
- [Orbit sums form a basis of the invariant subspace](../../../GroupTheory/characters-of-finite-groups/permutation-characters/orbits-and-double-transitivity/orbit-sums-basis-of-the-invariants.md), applied to the cyclic permutation of the degree-$d$ monomials in four variables. For $d=1,2,3$, agreement on their orbit sums gives agreement on every invariant of those degrees (Proposition 2, p. 5).

Domokos’s proof of Proposition 2, p. 5, compares invariant monomial orbit sums at the given vectors. Its upper bound for arbitrary rational representations uses the nonmodular Noether bound and the separation inequality recalled in §2, (2), p. 2; it is not a consequence of evaluating just one quartic.
- [Invariants through degree three for the four-cycle](four-cycle-invariants-through-degree-three.md)
- [Matching low-degree orbit-sum values for the order-four pair](order-four-pair-low-degree-orbit-sum-values.md)

## Expansion


The five-orbit-sum reduction and the matching evaluations together give agreement for every invariant of total degree at most three. Verify the quartic witness to distinguish the two orbits, then use the nonmodular Noether bound and the separating inequality in §2, (2), published p. 2 (arXiv p. 3), to obtain the upper bound for all finite-dimensional rational representations.

## Related results

- [Finitely generated ring of invariants](../finiteness-of-rings-of-invariants/invariants-fg.md)

## Sources

- Mátyás Domokos, [*Separating polynomial invariants over non-closed fields of finite abelian groups*](https://doi.org/10.1016/j.acha.2026.101877), *Applied and Computational Harmonic Analysis* **84** (2026), article 101877. Locators refer to the published copy in the Hungarian Academy of Sciences repository. Printed §4, Proposition 2 and its proof, p. 5, and §2, (2), p. 2 for the bound on the separating Noether number. The bound on generating degrees is recalled there from Fleischmann, Fogarty and Noether; the specific orbit pair is from Proposition 2.
