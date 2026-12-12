# A ring integrally closed in an ambient field is integrally closed in its fraction field

Let $R$ be a commutative ring with identity embedded in a field $L$. Assume that every element of $L$ satisfying a monic polynomial over $R$ belongs to the image of $R$. Then $R$ is integrally closed in its own field of fractions: every such integral fraction lies in $R$.

## Remarks

For relative integral closure itself, see [Taking integral closure twice in the same algebra](relative-integral-closure-is-idempotent.md).

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (July 19, 2020), Chapter 2, Corollary 2.16 and proof, p. 30, for the integral closure of a domain in an algebraic extension of its fraction field; this is a specialization of the credited result.
- Mathlib: [IsIntegrallyClosed.of_isIntegrallyClosedIn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L277 "IsIntegrallyClosed.of_isIntegrallyClosedIn").
