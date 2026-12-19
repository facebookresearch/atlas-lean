# Adding Witt vectors with disjoint coordinate supports

Let $p$ be prime and $R$ a commutative ring with identity. Let $J$ be a finite subset of an index set, and for each index $j$ let $x^{(j)}\in W_p(R)$. Suppose that for each Witt coordinate $k\geq 0$ there is at most one $j\in J$ with $x^{(j)}_k\ne0$. Then at every $n\geq0$ the $n$th coordinate of the sum in the Witt ring is

$$
 \left(\sum_{j\in J}x^{(j)}\right)_n=\sum_{j\in J}x^{(j)}_n .
$$

The sum on the right is in $R$. The hypothesis applies separately at every coordinate, not just at the one being read.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), Proposition 4.5, p. 13, for two disjointly supported summands; p. 14, immediately before Proposition 4.8, for the finite sum of vectors supported at single coordinates. The declaration allows an arbitrary finite family with disjoint coordinate supports.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.sum_coeff_eq_coeff_sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/TeichmullerSeries.lean#L42 "WittVector.sum_coeff_eq_coeff_sum").
