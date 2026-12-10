# Soundness and completeness for classical theories

Let $T$ be a classical theory, that is,
one that derives $\neg\neg B \to B$ for every proposition $B$, where $\neg B$ abbreviates
$B \to \bot$. For every finite set $\Gamma$ of propositions and every proposition $A$, the sequent
$\Gamma \vdash A$ is derivable from $T$ iff every Boolean valuation of the atoms that makes every
member of $T$ and every member of $\Gamma$ true also makes $A$ true.

Here $\bot$ is a distinguished atom, and these valuations may make it true or false.

## Remarks

Classicality is a property of the axiom theory $T$: each instance of double-negation elimination is derivable from it. The statement does not require $T$ to be the particular theory CPL. Unlike the version with falsum false, the consequence relation here allows either truth value for the distinguished atom.

See [The unrestricted consequence relation](bool-entails.md), [Soundness for arbitrary axiom theories](bool-sound-2.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L277-L279).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Theorem 1.5.13, p. 46, for the textbook semantics. Here falsum is a distinguished atom with no prescribed value.
