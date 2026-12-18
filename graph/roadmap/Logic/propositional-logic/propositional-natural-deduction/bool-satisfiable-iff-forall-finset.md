# Compactness

A set of propositions is satisfiable, with `⊥` false, iff each of its
finite subsets is.

## Remarks

For the whole set the witness is one valuation. On the finite-subset side the valuation may depend on the subset. Both sides require that falsum be false.

See [Satisfiability of a set](bool-satisfiable.md), [Model existence](bool-satisfiable-2.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L298-L309).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Exercise 8, p. 48, the compactness statement for propositional valuations.
