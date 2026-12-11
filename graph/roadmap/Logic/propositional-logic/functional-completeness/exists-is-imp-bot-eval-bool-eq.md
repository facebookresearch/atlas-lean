# Functional completeness of `→` and `⊥`

Every Boolean function of the atoms in a
finite list is the truth table, on valuations with `⊥` false, of a proposition built with
`→` alone.

## Remarks

Implication is the only internal connective. The leaves may be any atoms, including the distinguished atom $\bot$. One formula must agree with the given function on every valuation satisfying $v(\bot)=\mathrm{false}$.

See [The allowed syntax](is-imp-bot.md), [Preservation of truth values](eval-bool-to-imp-bot.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/FunctionalCompleteness.lean#L173-L178).

## Sources

- H. B. Enderton, [*A Mathematical Introduction to Logic*](https://sistemas.fciencias.unam.mx/~lokylog/images/Notas/la_aldea_de_la_logica/Libros_notas_varios/L_03_ENDERTON_A%20Mathematical%20Introduction%20to%20Logic,%20Second%202Ed.pdf), second edition (2001), §1.5, Theorem 15B, p. 47 (Boolean functions of positive arity), and Theorem 15D, p. 49 (the bases consisting of negation with conjunction or with disjunction). These are different bases from implication with a designated false atom.
