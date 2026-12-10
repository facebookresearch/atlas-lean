# The integral closure in an algebraic field extension is a normal domain

Let $A$ be an integral domain with fraction field $K$, let $L/K$ be an algebraic extension, and let $C$ be the integral closure of $A$ in $L$. Then $C$ is integrally closed in its own field of fractions: a fraction of elements of $C$ integral over $C$ belongs to $C$.

## Remarks

The formal theorem applies to a subring of a field that is integrally closed in that field. For $C\subseteq L$, the relative condition is [integralClosure_idem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean#L698 "integralClosure_idem"). The separate [integralClosure.isIntegrallyClosedOfFiniteExtension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L368 "integralClosure.isIntegrallyClosedOfFiniteExtension") assumes finite extension degree.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (July 19, 2020), Chapter 2, Corollary 2.16 and proof, p. 30.
- Mathlib: [IsIntegrallyClosed.of_isIntegrallyClosedIn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L277 "IsIntegrallyClosed.of_isIntegrallyClosedIn").
