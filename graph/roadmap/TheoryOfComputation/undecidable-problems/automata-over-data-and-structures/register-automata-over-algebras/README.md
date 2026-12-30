# Register automata over algebras

A [bottom-up register automaton](bottom-up-register-automaton.md) processes a [ranked tree](tree.md) from the leaves to the root, using [polynomial functions](is-polynomial.md) to update registers and produce [outputs](semantics.md). The pages below define the model and its functionality and equivalence problems, including the case of the [composition algebra](composition-algebra.md) of rational polynomials.

Boiret, Piórkowski and Schmude use registers over strings with concatenation to model streaming string transducers, and registers over tree contexts with substitution to model macro tree transducers. For the contrast between rational polynomials with and without composition, see the undecidability result below.

- [Register Algebra](register-algebra.md)
- [Is Polynomial](is-polynomial.md)
- [Is Polynomial Tuple](is-polynomial-tuple.md)
- [Register Transition](register-transition.md)
- [Bottom Up Register Automaton](bottom-up-register-automaton.md)
- [Tree](tree.md)
- [Reaches](reaches.md)
- [Semantics](semantics.md)
- [Functional](functional.md)
- [Deterministic](deterministic.md)
- [Equivalence Problem](equivalence-problem.md)
- [Monadic](monadic.md)
- [Composition Language](composition-language.md)
- [Composition Algebra](composition-algebra.md)
- [Bottom up register automata deterministic functional](bottom-up-register-automata-deterministi.md)
- [Equivalence of register automata over polynomials with composition is undecidable](undecidable-equivalence-over-composition.md)
- [The register automaton of a two-counter machine](register-automaton-of-a-two-counter-machine.md)
- [The register automaton of a two-counter machine detects computations reaching the last state](two-counter-runs-and-nonzero-outputs.md)
- [The one-letter guessing automaton is functional exactly when the last state is unreachable](one-letter-guessing-automaton-functionality.md)

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, "Reducing Transducer Equivalence to Register Automata Problems Solved by \"Hilbert Method\"", in *FSTTCS 2018*, LIPIcs 122, 2018, pp. 48:1–48:16, doi:[10.4230/LIPIcs.FSTTCS.2018.48](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48); numbering of arXiv:1806.04361v2 ([arXiv](https://arxiv.org/abs/1806.04361v2)): Section 2, the definitions of algebras, polynomial functions and composition algebras and the definition of bottom-up register automata; Section 4, the algebra of polynomials with composition.
