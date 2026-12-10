# Testing integral dependence over an ideal in its Rees algebra

Let $R\to S$ be a unital homomorphism of commutative rings, $I$ an ideal of $R$,
and $t$ an indeterminate. Form the Rees algebra $A=R[It]\subseteq R[t]$, generated
over $R$ by $at$ for $a\in I$. Regard $S[t]$ as an $A$-algebra through the induced
map on polynomials. For $x\in S$,

$$ x\text{ is integral over }I\quad\Longleftrightarrow\quad
xt\text{ is integral over }A\text{ in }S[t]. $$

On the right, integrality is ordinary ring integrality: $xt$ satisfies a monic
polynomial with coefficients in $A$.

## Depends on

- [Integral dependence over an ideal](integral-over-an-ideal.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The elements integral over a commutative ring form a subalgebra](../algebraic-integers-ring.md)

## Remarks

For the implication from integrality of $xt$ to the equation for $x$, see [Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_isIntegral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/Algebra/Ideal.lean#L46 "Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_isIntegral"). This is one direction, not the equivalence.

## Sources

- The Stacks Project Authors, [Tag 00H3](https://stacks.math.columbia.edu/tag/00H3), graded criterion and proof; [versioned text](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L8364-L8396).
