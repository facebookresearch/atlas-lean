# Enough roots of unity

A commutative monoid $M$ has enough roots of unity of exponent $n$, for a nonnegative integer $n$, if it contains a primitive $n$th root and the subgroup of units $u$ with $u^n=1$ is cyclic. A primitive root is an element $a$ with $a^n=1$ such that $n$ divides each nonnegative $k$ satisfying $a^k=1$.

## Idea

Existence of a primitive element and cyclicity of the root subgroup are separate parts of the hypothesis.

Source: [Mathlib, `HasEnoughRootsOfUnity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean#L27 "HasEnoughRootsOfUnity").

## Statements

- [A primitive element and a cyclic root subgroup](a-primitive-element-and-a-cyclic-root-subgroup.md)
- [Counting roots when there are enough](counting-roots-when-there-are-enough.md)
