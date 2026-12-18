# Craig interpolation for classical natural deduction

Let $A$ and $B$ be propositions such
that $A \to B$ is derivable without assumptions in classical propositional logic $\mathrm{CPL}$
(natural deduction with the axioms $\neg\neg C \to C$). Then there is a proposition $I$ whose
atoms all lie among the atoms common to $A$ and $B$ together with $\bot$, such that $A \to I$
and $I \to B$ are both derivable without assumptions in $\mathrm{CPL}$.

## Remarks

The premise is a derivation of the object-language implication $A\to B$ from the empty context in CPL. A single formula $I$ witnesses both conclusions. The atom condition permits falsum even if $A$ and $B$ share no other atom.

See [Semantic interpolation](exists-interpolant.md), [Truth-table completeness](../propositional-natural-deduction/derivable-in-cpl-iff.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Interpolation.lean#L257-L263).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Exercises 14–15, p. 48, for the derivability form of propositional interpolation.
