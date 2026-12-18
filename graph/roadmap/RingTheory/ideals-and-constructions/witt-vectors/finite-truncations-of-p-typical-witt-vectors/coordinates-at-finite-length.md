# The coordinates of a finite Witt vector

Let $p$ and $n$ be nonnegative integers and let $R$ be a set. The underlying set of length-$n$ Witt vectors with parameter $p$ is the set of functions

$$\{0,\ldots,n-1\}\longrightarrow R.$$

Thus its elements are tuples of $n$ Witt coordinates. For $n=0$ there is a single empty tuple. Neither a ring structure on $R$ nor primality of $p$ is needed to define this set; $p$ is a parameter for the arithmetic, not an additional coordinate.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Example 2.3(ii) and Definition 2.4, p. 5, and Remark 2.8, p. 6, for the Witt coordinates indexed by prime powers, or equivalently by their exponents. These passages use a ring and nonempty index sets.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L61 "TruncatedWittVector").
