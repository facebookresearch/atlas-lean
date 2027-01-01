# Finite essentially uninterpreted fragment

Fix a type $\sigma$ of sorts, a many-sorted first-order signature $L$ over $\sigma$, a family $V = (V_s)_{s \in \sigma}$ of free-variable types, an uninterpreted-symbol partition $U$ of $L$, a finite list $F = (C_0, \dots, C_{m-1})$ of clauses over $(L, V)$, and a seed choice $a$ of nullary symbols in the seeded signature $L^+$.

The clause list $F$ belongs to the *finite essentially uninterpreted fragment* (FEU) for $(U, a)$ if:

1. $F$ is an [essentially uninterpreted clause set](essentially-uninterpreted-clause-set.md) with respect to $U$; and
2. for every clause index $k \in \{0, \dots, m-1\}$, every sort $s \in \sigma$, and every variable $x \in V_s$ that occurs at some site in $C_k$ (so slot $(k, x)$ is active), the [relevant domain](relevant-domains.md) of slot $(k, x)$ for $(U, a)$ is finite.

If $F$ is empty, or if every clause of $F$ is empty or ground (no active clause-variable slots), the condition holds vacuously. Variables that do not occur in $C_k$ are not constrained.

## Related topics

- [Essentially uninterpreted clause set](essentially-uninterpreted-clause-set.md)
- [Relevant domains of a clause set](relevant-domains.md)
- [Stratified set-constraint system](stratified-set-constraints.md)
- [Complete instantiation for essentially uninterpreted formulas](../complete-instantiation-for-essentially-uninterpreted-formulas.md)

## Sources

- [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo Theories* (authors' copy, Section 3, definition of the finite essentially uninterpreted fragment FEU, p. 6)][ge2009complete].

[ge2009complete]: https://leodemoura.github.io/files/ci.pdf
