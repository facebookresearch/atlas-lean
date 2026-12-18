# Theory solvers for DPLL(T)

Literals are signed atom indices: pairs $(i, b)$ of a natural number $i$, the index of a theory atom, and a truth value $b$. A *theory solver* consists of two procedures on finite sets $M$ of literals:

1. a *check* that, given $M$, either reports that $M$ is consistent or returns a finite set $E$ of literals (a conflict explanation);
2. a *propagation* that, given $M$, either returns a literal $l$ together with a finite set $E$ of literals (its explanation) or makes no propagation; by default it makes none.

Soundness and completeness of a solver with respect to a theory are conditions imposed on these outputs separately.

## Related topics

- [Sound and complete consistency checking](check-eq-consistent-iff.md): for a sound and conflict-complete solver, the check reports consistency if and only if the background theory and the input have a model.
- [A propagated literal follows from the current input](entails-of-propagate.md): for a sound solver, every propagated literal is entailed by the background theory and the full input.

## Sources

- R. Nieuwenhuis, A. Oliveras and C. Tinelli, "Solving SAT and SAT modulo theories: from an abstract Davis–Putnam–Logemann–Loveland procedure to DPLL(T)", *Journal of the ACM* 53(6):937–977, 2006, <https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf>. The source describes theory solvers for an arbitrary theory $T$ on $T$-literals; the form above, with literals as signed atom indices and soundness and completeness kept apart from the solver, is given here.
