# Tilability of relational structures

Fix distinct binary relation symbols $H$ and $V$. A tile type is an ordered quadruple $t=(t_0,t_1,t_2,t_3)$ of natural numbers, with $\mathbb N=\{0,1,2,\ldots\}$. Its top, right, bottom, and left colors are $t_0,t_1,t_2,t_3$, respectively. Fix a family of pairwise distinct unary predicate symbols $P_t$, one for each $t\in\mathbb N^4$, named by their four coordinates and disjoint from $\{H,V\}$.

For a finite nonempty set $T$ of tile types, an $\{H,V\}$-structure $\mathfrak A$ with nonempty domain $A$ is $T$-tilable if it admits an expansion to $\{H,V\}\cup\{P_t:t\in T\}$ with the following properties:

- Every element of $A$ belongs to exactly one predicate $P_t$ with $t\in T$.
- For all $a,b\in A$ and $t,s\in T$ with $P_t(a)$ and $P_s(b)$, an edge $H(a,b)$ requires $t_1=s_3$, and an edge $V(a,b)$ requires $t_0=s_2$.

The expansion keeps the domain and the interpretations of $H$ and $V$ unchanged.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Kontinen, A. Kuusisto and J. Virtema, "Decidability of Predicate Logics with Team Semantics", MFCS 2016, doi:10.4230/LIPIcs.MFCS.2016.60; arXiv:1410.5037v2, Section 4, definitions of tile types and tilability preceding Theorem 10, pp. 8–9.
