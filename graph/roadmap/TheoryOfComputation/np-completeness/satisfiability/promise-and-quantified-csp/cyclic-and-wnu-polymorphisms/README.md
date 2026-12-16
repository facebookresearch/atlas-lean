# Cyclic and weak near-unanimity polymorphisms

Fix a finite promise template. At a specified arity there are only finitely many operations to test. What happens if the arity is not specified? Even with at most three elements on the input side of the template, no algorithm decides whether a cyclic polymorphism exists at some prime arity, or whether a weak near-unanimity polymorphism exists at some arity at least three. Asking for every arity, all but finitely many, or infinitely many in the respective ranges gives six more undecidable problems.

## The two identities

- [Cyclic polymorphisms](cyclic-polymorphism.md)
- [Weak near-unanimity polymorphisms](weak-near-unanimity-polymorphism.md)
- [A cyclic polymorphism has a minor of prime arity](prime-arity-cyclic-minor.md)

## From tilings to arities

- [Two tiling reductions to polymorphism existence](tiling-reductions.md)
- [Undecidability for cyclic polymorphisms](undecidability-of-cyclic-arities.md)
- [Undecidability for weak near-unanimity polymorphisms](undecidability-of-wnu-arities.md)

## Comparison with ordinary CSPs

For a single finite structure, the existence of a nontrivial cyclic polymorphism and the existence of a WNU polymorphism are equivalent, decidable conditions; they characterize tractability if $\mathrm{P}\ne\mathrm{NP}$. Having WNUs of **every** arity at least three characterizes bounded width instead. The undecidability results above concern pairs of structures, not this ordinary CSP setting.

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, pp. 1313–1350, doi:10.1109/FOCS63196.2025.00070. The numbering here follows arXiv:2504.04639v4, §1 (ordinary CSP comparison), Theorem 1.2 and §§9.4–9.5.
