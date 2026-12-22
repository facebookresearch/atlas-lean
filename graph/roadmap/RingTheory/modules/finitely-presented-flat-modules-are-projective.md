# A finitely presented flat module is projective

Let $R$ be a commutative ring with identity and $M$ an $R$-module. Suppose that

- $M$ is flat: tensoring over $R$ with $M$ preserves injective maps of $R$-modules, and
- $M$ is finitely presented: it has a finite generating set for which the module of relations is finitely generated.

Then $M$ is projective, that is, a direct summand of a free $R$-module.

## Sources

- Mathlib, [`Module.Flat.projective_of_finitePresentation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L286-L288), with the [ring and module assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L58).
