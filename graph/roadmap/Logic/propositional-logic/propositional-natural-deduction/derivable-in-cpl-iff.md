# Completeness for truth tables

Let $\Gamma$ be a finite set of propositions and $A$ a
proposition. The sequent $\Gamma \vdash A$ is derivable in classical propositional logic (natural
deduction with every instance of $\neg\neg B \to B$ as an axiom, where $\neg B$ abbreviates
$B \to \bot$) iff every Boolean valuation $v$ of the atoms with $v(\bot) = \mathrm{false}$ that
makes every member of $\Gamma$ true also makes $A$ true.

## Remarks

The axiom theory is fixed; the finite assumption set and the conclusion vary. The classical axioms are true under every valuation making falsum false. The empty context gives the special case of validity.

See [Truth of the classical axioms](eval-bool-of-mem-cpl.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L286-L291).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Theorem 1.5.13, p. 46 (classical derivability and consequence). Here CPL uses the indicated double-negation axiom scheme.
