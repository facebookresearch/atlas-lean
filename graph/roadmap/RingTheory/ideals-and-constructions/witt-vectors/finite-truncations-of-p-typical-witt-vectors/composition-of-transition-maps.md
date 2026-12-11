# Composing two Witt truncations gives the direct truncation

Let $p$ be prime and $R$ a commutative ring with identity. For lengths $a\leq b\leq c$, all nonnegative, write $\rho_{a,b}:W_b(R)\to W_a(R)$ for coordinate truncation. As homomorphisms from $W_c(R)$ to $W_a(R)$,

$$\rho_{a,b}\circ\rho_{b,c}=\rho_{a,c}.$$

In particular the omitted coordinates are determined by the final length, not by the intermediate length.

## Related results

- [Shortening a finite Witt vector is surjective](shortening-a-truncation.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Proposition 4.4(3), p. 13, for projections to smaller nonempty index sets. The composition identity is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector.truncate_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L359 "TruncatedWittVector.truncate_comp").
