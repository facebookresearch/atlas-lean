# Listing finite simplicial complexes of a given size

There is a single algorithm that takes a positive integer $m$ and halts with a finite list of finite abstract simplicial complexes with exactly $m$ nonempty simplices, counting all dimensions. The list contains a representative of every simplicial isomorphism class of that size; repetitions are allowed. Complexes are given by their face lists, not by coordinates of vertices in Euclidean space.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Simplicial isomorphism of finite complexes](simplicial-isomorphism.md)
- [Turing computable equals recursive](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md), for computability with the finite lists encoded by natural numbers

## Proof depends on

None.

## Sources

- G. Kuperberg, [*Algorithmic homeomorphism of 3-manifolds as a corollary of geometrization*](https://arxiv.org/pdf/1508.06720v4), Pacific Journal of Mathematics 301 (2019), 189–241, §2.1, p. 3 of the linked version, on finite input encodings, and the opening of the proof of Proposition 3.5, p. 6, on finiteness and recursive generation before the test for geometric subdivision.
