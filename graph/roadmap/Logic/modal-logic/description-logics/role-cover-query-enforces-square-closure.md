# Falsifying the square-closure query under a role cover forces squares to close

Let $\mathcal I$ be an interpretation of the role names $v$, $h$, and $\bar v$ in the square-closure query $Q$. Assume $v^{\mathcal I}\cup\bar v^{\mathcal I}=\Delta^{\mathcal I}\times\Delta^{\mathcal I}$ and that $\mathcal I$ does not satisfy $Q$. For all $a,b,c,d\in\Delta^{\mathcal I}$, not necessarily distinct, if $(a,b)\in v^{\mathcal I}$ and $(a,c),(b,d)\in h^{\mathcal I}$, then $(c,d)\in v^{\mathcal I}$. The two covering relations need not be disjoint.

## Depends on

- [Interpretation](../alc-description-logic/interpretation.md)
- [Conjunctive Query](description-logics-with-cardinality-constraints/conjunctive-query.md)
- [The four-variable square-closure query](square-closure-query.md)

## Proof depends on

None.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and query answering in description logics with global and local cardinality constraints", ECAI 2020, IOS Press, 2020, doi:10.3233/FAIA200146; arXiv:2002.06072v1, Section 6, equations (5)–(6) and the explanation preceding (6), pp. 23–24.
