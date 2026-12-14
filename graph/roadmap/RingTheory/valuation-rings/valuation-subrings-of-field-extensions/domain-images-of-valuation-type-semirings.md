# Domain images of semirings with comparable right multiples

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Suppose that for every $a,b\in R$ there is a $c\in R$ such that $ac=b$ or $bc=a$. If $f:R\to D$ is a surjective unital semiring homomorphism and $D$ is a commutative integral domain, then $D$ is a valuation ring.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.50.9, Tag 088Y](https://stacks.math.columbia.edu/tag/088Y), for the prime-quotient case: the source is a valuation domain and the image is its quotient by a prime. It does not state the general surjective image result for a possibly nonassociative semiring.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Function.Surjective.valuationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L431 "Function.Surjective.valuationRing"), [PreValuationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L55 "PreValuationRing").
