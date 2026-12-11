# Units and non-zero-divisors in a left Artinian ring

Let $R$ be an associative unital ring satisfying the descending chain condition on left ideals. For $a\in R$, the following are equivalent:

1. There exists $b\in R$ with $ab=ba=1$.
2. For every $x\in R$, both $ax=0\Rightarrow x=0$ and $xa=0\Rightarrow x=0$.

Thus being a unit is exactly being a non-zero-divisor on both sides. In a nonzero ring this excludes $a=0$. The criterion also permits the zero ring: there the sole element is the identity and neither annihilator test has a nonzero witness.

## Related results

- [An Artinian integral domain is a field](../artinian-domain-field.md)

## Sources

- Josh Carr, [*Classical Rings*](https://billcookmath.com/theses/2016-05-Josh_Carr-Classical_Rings_%28double_spaced%29.pdf), honors thesis, Appalachian State University, May 2016, Theorem 6.2, pp. 37–38, for the commutative Artinian ring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.isUnit_iff_mem_nonZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L475 "IsArtinianRing.isUnit_iff_mem_nonZeroDivisors").
