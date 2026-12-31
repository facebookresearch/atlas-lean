# Divisibility of Clifford multiplicities

Let $G$ be a finite group, $N$ a normal subgroup and $k$ an algebraically closed field of characteristic zero. Let $V$ be an irreducible finite-dimensional $k$-representation of $G$. In a decomposition of the restriction of $V$ to $N$ as a direct sum of simple $k[N]$-modules, choose a summand $W$ and let $e$ be the number of summands isomorphic to $W$.

Let $T=I_G(W)$ be the inertia group of $W$: the elements $g\in G$ for which replacing the action of each $n\in N$ on $W$ by that of $gng^{-1}$ gives an isomorphic $N$-module. Then $e$ divides $[T:N]$.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Restriction of a group representation to a subgroup](restriction-to-a-subgroup.md)
- [Inertia group of a module](inertia-group.md)

## Proof depends on

- [Clifford’s theorem on semisimplicity of restriction](semisimple-restriction-to-a-normal-subgroup.md)
- [Homogeneous component of a simple module type](homogeneous-component.md)
- [Recovering a simple module by induction from its inertia group](clifford-induction-from-a-component.md), for simplicity of the homogeneous component over $T$
- [Schur's lemma, dimension form](../../../finite-group-representations/schur-s-lemma-and-multiplicities/finrank-intertwining-map-eq-one-or-zero.md)
- [Multiplicity equals the dimension of the intertwining space](../../../finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Removing the scalar factor in projective degree divisibility](removing-the-scalar-factor-in-projective-degree-divisibility.md)

## Expansion

- The evaluation isomorphism from $W\otimes_k\operatorname{Hom}_{k[N]}(W,V)$ onto the $W$-homogeneous component of $V$.
- The irreducible projective action of $T/N$ on the multiplicity space $\operatorname{Hom}_{k[N]}(W,V)$.

## Sources

The main result is derived here.

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Rep.res`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Rep/Res.lean#L42) and [`Representation.IntertwiningMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Intertwining.lean#L35), for the conventions on restriction and intertwining maps.
