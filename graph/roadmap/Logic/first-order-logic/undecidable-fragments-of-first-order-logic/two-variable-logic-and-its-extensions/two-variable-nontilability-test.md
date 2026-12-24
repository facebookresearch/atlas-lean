# Two-variable first-order test for non-tilability

There is a computable map defined on all finite nonempty sets $T$ of tile types, sending each $T$ to an $\mathrm{FO}^2$ sentence $\varphi_T$ over $\{H,V\}\cup\{P_t:t\in T\}$, with the predicate names fixed by the tile types. The input $T$ is encoded as the lexicographically sorted list of its quadruples. For every $\{H,V\}$-structure $\mathfrak A$ with nonempty domain, $\mathfrak A$ is not $T$-tilable if and only if every expansion of $\mathfrak A$ to this vocabulary satisfies $\varphi_T$ in ordinary first-order semantics.

## Depends on

- [Tilability of relational structures](tilability-of-relational-structures.md)
- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)

## Proof depends on

None.

## Sources

- J. Kontinen, A. Kuusisto and J. Virtema, "Decidability of Predicate Logics with Team Semantics", MFCS 2016, doi:10.4230/LIPIcs.MFCS.2016.60; arXiv:1410.5037v2, Section 4, Lemma 12, p. 9.
