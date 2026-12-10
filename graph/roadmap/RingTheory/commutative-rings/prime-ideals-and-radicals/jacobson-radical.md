# Jacobson radical of a commutative ring

Let $R$ be a commutative ring with identity. The *Jacobson radical* $\operatorname{rad}(R)$ of $R$ is the intersection of all [maximal ideals](maximal-ideal.md) of $R$.

## Depends on

- [Maximal ideal of a commutative ring](maximal-ideal.md)

## Remarks

- Its elements are described through units in [Units characterization of the Jacobson radical of a commutative ring](../jacobson-radical-unit-characterization.md).
- Mathlib defines the Jacobson radical of every ring as that of the ring regarded as a module over itself, [Ring.jacobson](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Radical.lean#L130 "Ring.jacobson"), and proves that it is the intersection of the maximal (left) ideals, [Ring.jacobson_eq_sInf_isMaximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Radical.lean#L132 "Ring.jacobson_eq_sInf_isMaximal").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Definition (3.1), p. 11.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, Definition 2.6, p. 6.
- The Stacks Project Authors, *The Stacks Project*, Section 10.3, Basic notions, Tag 00AR, https://stacks.math.columbia.edu/tag/00AR, the item on the Jacobson radical.
