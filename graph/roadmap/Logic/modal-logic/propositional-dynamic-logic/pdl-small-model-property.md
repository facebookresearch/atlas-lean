# Small model property for PDL

If a PDL formula $\varphi$ is true at some world of some standard PDL model, then it is true
at a world of a standard PDL model with at most $2^{|\operatorname{FL}(\varphi)|}$ worlds.
The original model need not be finite. The bound counts worlds, not program labels or atoms.

To obtain this bound, view the input model as a nonstandard interpretation with iteration
chosen to be reflexive-transitive closure. Its filtration preserves truth at the selected
world, and its classes inject into the Boolean truth assignments to
$\operatorname{FL}(\varphi)$.

## Depends on

- [Fischer–Ladner closure for PDL](fischer-ladner-closure.md)
- [PDL model](propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

- [PDL filtration lemma](pdl-filtration-lemma.md)
- [Unfolding the box of an iteration](propositional-dynamic-logic-pdl/sat-box-star-unfold.md)
- [PDL induction restricted to reachable states](partial-correctness-and-loop-invariants-for-pdl/sat-box-star-induction.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §6.2, Theorem 6.5, pp. 198–199 (the quotient bound before using the bound on the size of the closure), and §6.3, pp. 199–200 (standard interpretations satisfy the nonstandard axioms).
- A. Platzer, [*Theory of Dynamic Logic*](https://www.cs.cmu.edu/~fp/courses/15816-s10/lectures/25-DLtheo.pdf), 15-816 Lecture 25, April 27, 2010, Theorem 4, p. L25.4 (the bound in terms of the size of the closure).
