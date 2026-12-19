# Separating degrees for cyclic groups of prime order over the rationals

For a finite group $G$ acting linearly on a finite-dimensional rational vector space $V$, write $\mathbb Q[V]^G$ for the coordinate polynomials with rational coefficients that are unchanged by the action. Define $\beta_{\mathrm{sep}}(G,V)$ as the least positive integer $d$ such that, for every pair $v,w\in V$ in distinct $G$-orbits, some $f\in\mathbb Q[V]^G$ of total degree at most $d$ satisfies $f(v)\ne f(w)$. Let $\beta_{\mathrm{sep}}^{\mathbb Q}(G)$ be the maximum of these least degrees over all finite-dimensional rational representations of $G$.

Let $G=C_p$ be cyclic of prime order $p$. In its regular representation on $V=\{v:G\to\mathbb Q\}$, with $(g\cdot v)(h)=v(g^{-1}h)$, any two distinct orbits are distinguished by an invariant of degree at most three. For the maximum over representations, the sharp values are

$$\beta_{\mathrm{sep}}^{\mathbb Q}(C_p)=\begin{cases}2,&p=2,\\3,&p\text{ odd}.\end{cases}$$

These statements separate rational vectors, not just vectors satisfying a genericity condition. The equality specifies a worst case, not the least degree for every individual representation.

## Depends on

- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), for a representation as a homomorphism to linear endomorphisms; here the field is $\mathbb Q$.
- [Cyclic Permutation](../../../RepresentationTheory/representations-of-groups/permutation-and-regular-representations/cyclic-permutation.md), with trivial action on the scalar values: a generator cyclically shifts the function coordinates.
- [Regular functions](../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/regular-function.md), for the coordinate polynomials in a basis.
- [Evaluation of a regular function at a point](../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)
- [Invariant polynomial of a matrix group](../finiteness-of-rings-of-invariants/is-invariant.md), for the invariance condition under linear substitutions; its page uses complex coefficients, whereas the separating polynomials here have rational coefficients.

## Proof depends on

- [Embedding a cyclotomic extension of the rationals](../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/exists-ring-hom-zeta-eq-of-is-cyclotomic.md), for realizing the $p$th cyclotomic field inside $\mathbb C$.
- [Second orthogonality relation for characters](../../../RepresentationTheory/finite-group-representations/characters-of-representations/column-orthogonality.md), for the character identity used in the change of basis (7).
- [Orbit sums form a basis of the invariant subspace](../../../GroupTheory/characters-of-finite-groups/permutation-characters/orbits-and-double-transitivity/orbit-sums-basis-of-the-invariants.md), applied to the permutation of degree-$d$ monomials in the regular coordinates. For $K=\mathbb Q(\zeta_p)$, Domokos uses that the rational invariants in each degree span the invariants of that degree over $K$. Thus equality on rational invariants through degree three gives equality on the character-coordinate invariants in (8) (proof of Theorem 1, p. 4).
- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §5 for irreducibility of the cyclotomic polynomial over $\mathbb Q$.
- [Maschke's theorem: invariant complements](../../../RepresentationTheory/representations-of-groups/semisimple-representations/maschke-invariant-complement.md), for the semisimplicity input; its Remarks include the form valid when the group order is nonzero in the coefficient field.

In §4 Domokos extends scalars to $\mathbb Q(\zeta_p)$ and uses the minimal polynomial $1+X+\cdots+X^{p-1}$: a nonconstant rational vector has no vanishing nontrivial character coordinate. Proposition 1 then applies to such vectors; the trivial character and products of coordinates indexed by a character and its inverse handle constant vectors and distinguish the two cases. The proof of Corollary 1 uses the reductions for direct sums of regular representations recalled on p. 5. For odd $p$ it gives two distinct orbits agreeing on all invariants of degrees one and two; for $p=2$ it uses (2) and the regular representation.
- [Nontrivial character coordinates vanish exactly on constant rational vectors](prime-order-character-coordinate-vanishing.md)
- [An odd prime cyclic shift pair indistinguishable in degree two](odd-prime-cyclic-shift-quadratic-obstruction.md)

## Expansion


The proof lemmas identify when a nontrivial character coordinate vanishes and give an explicit witness that degree two is insufficient for odd $p$. Complete the cubic upper bound by passing from rational invariants to the character-coordinate tests and applying the orbit criterion, treating constant vectors separately. For the bound on arbitrary rational representations, justify the reduction from sums of regular representations to one regular representation and the comparison with direct summands. Establish the sharp value for $p=2$ separately.

## Related results

- [Finitely generated ring of invariants](../finiteness-of-rings-of-invariants/invariants-fg.md)

## Sources

- Mátyás Domokos, [*Separating polynomial invariants over non-closed fields of finite abelian groups*](https://doi.org/10.1016/j.acha.2026.101877), *Applied and Computational Harmonic Analysis* **84** (2026), article 101877. Locators refer to the published copy in the Hungarian Academy of Sciences repository. Printed §2, p. 2 (separating degree and separating Noether number); §3, Proposition 1, p. 3; §4, Theorem 1 and Corollary 1, pp. 4–5. For the direct-sum reductions Domokos recalls his *Typical separating invariants*, Propositions 4.3–4.4, and Draisma–Kemper–Wehlau, *Polarization of separating invariants*, Theorem 3.4, in the proof on p. 5.
