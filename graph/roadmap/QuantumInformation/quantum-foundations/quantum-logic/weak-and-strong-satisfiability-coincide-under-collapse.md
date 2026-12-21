# Weak and strong satisfiability coincide under collapse

For a [partial Boolean algebra](satisfiability-in-projector-partial-algebras.md) $A$ and a binary relation $\circledcirc$ on $A$, a *$\circledcirc$-quotient* $A \backslash \circledcirc$ is a partial Boolean algebra with a morphism $\upsilon : A \to A \backslash \circledcirc$ such that $\upsilon(a) = \upsilon(b)$ whenever $a \circledcirc b$, and such that every morphism $h : A \to B$ into a partial Boolean algebra with $h(a) = h(b)$ whenever $a \circledcirc b$ factors as $h = \bar h \circ \upsilon$ for a unique morphism $\bar h$. A class $\mathcal{C}$ of partial Boolean algebras is *closed under collapse* if for every $A \in \mathcal{C}$ and every $a \in A$ with $a \ne 0_A$, the quotient $A \backslash \circledcirc$ for $\circledcirc = \{(a, 1_A)\}$ lies in $\mathcal{C}$.

**Proposition.** If $\mathcal{C}$ is a class of partial Boolean structures that is closed under collapse and does not contain a trivial structure (one in which $0 = 1$), then a propositional formula is $\mathcal{C}$-weakly satisfiable if and only if it is $\mathcal{C}$-strongly satisfiable: $\mathbf{SAT}^{\ne 0}(\mathcal{C}) = \mathbf{SAT}^{=1}(\mathcal{C})$.

Dawar and Shah (Proposition 3.3) assume $\mathcal{C}$ is an isomorphism-closed class of partial Boolean algebras; the general statement for arbitrary partial Boolean structures without assuming the partial Boolean algebra axioms is derived here.

## Sources

- Anuj Dawar and Nihil Shah, "Complexity of satisfiability in Kochen–Specker partial Boolean algebras", in *41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026)*, LIPIcs 380, 37:1–37:25, 2026, doi:[10.4230/LIPIcs.LICS.2026.37](https://doi.org/10.4230/LIPIcs.LICS.2026.37). Numbering of the version read, arXiv:2602.24164v1: Definition 2.3 (quotients), Definition 3.2 (closure under collapse) and Proposition 3.3.
