# Weakly regular sequence on a module

Fix a module $M$ over a commutative ring $R$ with identity. A finite ordered list $a_1,\ldots,a_n$ in $R$ is **weakly regular on $M$** when, for every $1\le i\le n$, multiplication by $a_i$ is injective on $M/(a_1,\ldots,a_{i-1})M$. For $i=1$ the ideal of preceding elements is zero. This condition makes no requirement that $M/(a_1,\ldots,a_n)M$ be nonzero.

## Related results

- [Regular sequence on a module](../../regular-sequence.md)

## Sources

- The Stacks Project, *Commutative Algebra*, [Definition 10.68.1 (Tag 00LF)](https://stacks.math.columbia.edu/tag/00LF), revision 58aa52616ac4dd2abbe09658e4f090f126371076, condition (1) and the paragraph immediately after the definition, which distinguishes the convention without a nonzero final quotient.
- Mathlib: [RingTheory.Sequence.IsWeaklyRegular](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/RegularSequence.lean#L136 "RingTheory.Sequence.IsWeaklyRegular").
