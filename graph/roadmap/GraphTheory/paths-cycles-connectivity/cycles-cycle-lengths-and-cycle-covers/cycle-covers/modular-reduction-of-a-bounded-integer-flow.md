# A bounded nowhere-zero integer flow reduces to a nowhere-zero modular flow

Let $G$ be a finite loopless multigraph with an orientation, and let $m$ be a positive integer. If an integer flow $f$ satisfies $0<|f(e)|<m$ for every edge $e$, then reducing each $f(e)$ modulo $m$ gives a nowhere-zero flow on the same orientation with values in $\mathbb Z/m\mathbb Z$.

## Expansion

Comparison of the statement with the passage in Diestel, §6.3, immediately before Theorem 6.3.3.

## Depends on

- [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md)
- [Integers modulo a natural number](integers-modulo-a-natural-number.md): the residue labels use the representatives $0,\ldots,m-1$.
- [Ring structure on the integers modulo a natural number](ring-structure-on-integers-modulo-a-natural-number.md): its additive group supplies the addition and subtraction in the conservation equation.
- [The integer cast as a ring homomorphism](integer-cast-ring-homomorphism.md): the reduction map sends each integer label to its image in $\mathbb Z/m\mathbb Z$.

## Proof depends on

- [Additive monoid homomorphisms preserve finite sums](../../../../Algebra/not-yet-classified/tensor-hom-functoriality/tensor-hom-sum.md): the sums of outgoing and incoming labels at each vertex are preserved separately.
- [Kernel of integer reduction modulo a natural number](kernel-of-integer-reduction.md): an edge label maps to zero precisely when $m$ divides it.
- [Absolute value of a divisor of a nonzero integer](absolute-value-of-an-integer-divisor.md): a nonzero multiple of $m$ has absolute value at least $m$.

## Sources

- R. Diestel, *Graph Theory*, 6th ed. (2025), §6.3, the text before Theorem 6.3.3 (not read; unverified), for the statement.
- Mathlib, `Mathlib/Data/ZMod/Basic.lean`, `ZMod.intCast_zmod_eq_zero_iff_dvd`, for the kernel of reduction.
