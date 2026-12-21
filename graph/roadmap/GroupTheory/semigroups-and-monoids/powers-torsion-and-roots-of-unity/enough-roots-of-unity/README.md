# Enough roots of unity

A commutative monoid $M$ has enough roots of unity of exponent $n$, for a nonnegative integer $n$, if it contains a primitive $n$th root and the subgroup of units $u$ with $u^n=1$ is cyclic. A primitive root is an element $a$ with $a^n=1$ such that $n$ divides each nonnegative $k$ satisfying $a^k=1$.

## Idea

Enough roots give a concrete duality: if $G$ is a finite cyclic group and $M$ has enough roots of exponent $|G|$, the homomorphisms from $G$ to the unit group of $M$ form a group isomorphic to $G$.

Sources:

- [Mathlib, `HasEnoughRootsOfUnity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean#L27 "HasEnoughRootsOfUnity").
- [Mathlib, `IsCyclic.monoidHom_equiv_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean#L106 "IsCyclic.monoidHom_equiv_self").

## Statements

- [A primitive element and a cyclic root subgroup](a-primitive-element-and-a-cyclic-root-subgroup.md)
- [Counting roots when there are enough](counting-roots-when-there-are-enough.md) — This gives a numerical consequence of having enough roots: for positive $n$, the subgroup of $n$th roots has exactly $n$ elements.
