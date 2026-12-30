# Ground instantiation of a clause set

Fix a type $\sigma$ of sorts, a many-sorted first-order signature $L$ over $\sigma$, a family $V = (V_s)_{s \in \sigma}$ of free-variable types, an uninterpreted-symbol partition $U$ of $L$, a finite list $F = (C_0, \dots, C_{m-1})$ of clauses over $(L, V)$, and a seed choice $a$ of nullary symbols in the seeded signature $L^+$.

A ground clause over $L^+$ (a finite list of signed equalities and predicate applications with empty free-variable family) belongs to the *ground instantiation* $F^*$ of $F$ for $(U, a)$ if there exist a clause index $k \in \{0, \dots, m-1\}$ and a partial simultaneous grounding $\rho$ allowed by the [relevant domains](relevant-domains.md) of $F$ for $(U, a)$ at clause $k$ (so $\rho(x)$ lies in the relevant domain of slot $(k, x)$ whenever $\rho(x)$ is defined) such that $C_k$ and the ground clause have the same length and, at each literal position, the two literals have the same sign and the ground atom is obtained from the atom of $C_k$ by grounding every argument term under $\rho$ (preserving built-in equality or the predicate symbol, lifting original function symbols to $L^+$, and substituting every occurrence of each variable in $C_k$ simultaneously by the same ground term).

If $F$ is empty, $F^* = \emptyset$. If a clause $C_k$ is empty, the empty ground clause belongs to $F^*$ (via the everywhere-undefined grounding). If $C_k$ is ground, its embedded ground clause over $L^+$ belongs to $F^*$. The definition does not require $F$ to be essentially uninterpreted.

## Related topics

- [Essentially uninterpreted clause set](essentially-uninterpreted-clause-set.md)
- [Relevant domains of a clause set](relevant-domains.md)
- [Projection models agree with models of the instantiation](../relevant-domain-instantiation-preserves-ground-terms.md)
- [Complete instantiation for essentially uninterpreted formulas](../complete-instantiation-for-essentially-uninterpreted-formulas.md)

## Sources

- [Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in Satisfiability Modulo Theories* (authors' copy, Section 3, definition of $F^*$, p. 5)][ge2009complete].

[ge2009complete]: https://leodemoura.github.io/files/ci.pdf
