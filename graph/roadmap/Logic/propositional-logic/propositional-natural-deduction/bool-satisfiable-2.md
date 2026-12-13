# Model existence for propositional natural deduction

Let $T$ be an intuitionistic theory,
that is, one that derives $\bot \to B$ for every proposition $B$. If a set $S$ of propositions is
consistent relative to $T$, then $T \cup S$ is satisfiable: some Boolean valuation $v$ of the atoms
with $v(\bot) = \mathrm{false}$ makes every member of $T$ and every member of $S$ true.

## Remarks

The assumption about $T$ is derivability of ex falso, not double-negation elimination. The set $S$ need not be finite. A single valuation must satisfy every member of $T\cup S$.

See [Relative consistency](consistent-with.md), [Truth in a maximal extension](eval-bool-eq-true-iff.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L226-L234).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Lemma 1.5.11, p. 45, on the existence of a valuation for a consistent set. Here consistency is relative to the separate axiom theory $T$.
