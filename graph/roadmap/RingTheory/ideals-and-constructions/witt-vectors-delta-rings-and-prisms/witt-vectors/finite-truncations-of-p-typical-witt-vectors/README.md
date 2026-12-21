# Finite truncations of p-typical Witt vectors

Let $p$ and $n$ be nonnegative integers and let $R$ be a set. The underlying set of length-$n$ Witt vectors with parameter $p$ is the set of functions

$$\{0,\ldots,n-1\}\longrightarrow R.$$

Thus its elements are tuples of $n$ Witt coordinates. For $n=0$ there is a single empty tuple. Neither a ring structure on $R$ nor primality of $p$ is needed to define this set; $p$ is a parameter for the arithmetic, not an additional coordinate.

## Idea

Truncation retains an initial segment of the Witt coordinates, not their ghost components. Transition maps forget further coordinates, compatibly with projecting from the full Witt ring.

Related reading: [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md).

## Statements

- [The coordinates of a finite Witt vector](coordinates-at-finite-length.md)
- [The ring structure on a finite Witt vector](finite-witt-ring.md)
- [Every finite Witt vector lifts to an infinite Witt vector](projection-onto-finite-length.md)
- [The kernel of truncation is detected by the first Witt coordinates](kernel-at-finite-length.md)
- [Shortening a finite Witt vector is surjective](shortening-a-truncation.md)
- [Composing two Witt truncations gives the direct truncation](composition-of-transition-maps.md)
- [The truncation kernels have zero intersection](intersection-of-truncation-kernels.md)
- [Compatible maps into the finite Witt rings determine a unique map](compatible-maps-into-the-tower.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Example 2.3(ii) and Definition 2.4, p. 5, Remark 2.9(4), p. 6, and Notation 4.1, p. 12, for the positive-length prime-power index sets and the inverse limit as rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the finite ring structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L265-L273) and [the compatible-family bijection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L464-L474), including length zero and a unital semiring as source of the homomorphisms.
