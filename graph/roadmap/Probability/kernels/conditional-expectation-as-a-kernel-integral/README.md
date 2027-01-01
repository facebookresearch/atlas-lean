# Conditional expectation as a kernel integral

On a standard Borel space with a finite measure $\mu$, let $\mathcal G$ be a sub-sigma-algebra of the ambient measurable structure. For any integrable function into a real Banach space, its conditional expectation given $\mathcal G$ agrees $\mu$-almost everywhere with its integral against the conditional expectation kernel at the input point.

## Idea

The kernel stores a conditional law independently of the function being averaged. An indicator then reads off a conditional probability from that same law.

## Statements

- [An integral version of conditional expectation](an-integral-version-of-conditional-expectation.md) (`ProbabilityTheory.condExp_ae_eq_integral_condExpKernel`)
- [Conditional expectation of a function of a pair as a conditional-distribution integral](conditional-expectation-of-a-function-of-a-pair.md) (`ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib`)
- [Integrability against the conditional distribution](integrability-against-the-conditional-distribution.md) (`MeasureTheory.Integrable.condDistrib_ae`)
