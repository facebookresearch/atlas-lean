# Finite relational structures are Σ₁-elementarily definable in finite simple graphs

Let $L$ be a finite relational language with equality and non-equality relation symbols $R_1, \dots, R_m$ ($m \geq 0$), each of positive arity. Let $\text{F-}L\text{-Structures}$ be the class of all finite nonempty $L$-structures, and let $\mathcal{G}_{\mathrm{fin}}$ be the class of all finite nonempty undirected [simple graphs](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) $(V, E)$ (where $E$ is symmetric and irreflexive), viewed as structures in the first-order language $L_G = \{E\}$ without equality. Then $\text{F-}L\text{-Structures}$ is [$\Sigma_1$-elementarily definable](sigma-k-elementary-definability.md) (without parameters) in $\mathcal{G}_{\mathrm{fin}}$.

## Remarks

The source's claims beyond the statement above. Nies proves this inside the proof of Theorem 4.2 (pp. 18–20, Figure 1 on p. 19), adapting ideas from Lerman, *Degrees of Unsolvability*, Springer, 1983 (not read; unverified). Writing $R_0$ for equality and $R_{n+m+1}^A$ for the complement of $R_n^A$ ($0 \leq n \leq m$), Nies uses existential formulas $\mathrm{Cyc}_h(x)$ expressing that $x$ lies on an induced $2h$-cycle ($h \geq 3$), sets $\mathrm{Cyc}_{a,b}(x) \equiv \mathrm{Cyc}_a(x) \wedge \mathrm{Cyc}_b(x)$, defines the universe $U_A$ by $\varphi_U(x) \equiv \mathrm{Cyc}_{3,4}(x)$, marks each tuple $t \in T_n$ of $R_n^A$ by $\mathrm{Cyc}_{4n+5, 4n+6}(t)$, and links $t$ to its $i$-th coordinate $a_i$ by a chordless path of length $N + 2i$ whose internal vertices carry $\mathrm{Cyc}_{4n+7, 4n+8}$, with $N = 4(2m + 1) + 8$ (pp. 19–20). In the graph built from $A$, the formula $\varphi_{R_0}$ for equality defines the identity relation on $U_A$ itself (p. 20), so the quotient in the definition of [$\Sigma_1$-elementary definability](sigma-k-elementary-definability.md) identifies no two distinct elements of $U_A$. On p. 20, Nies's prose refers to cycles of cardinality $4n+7$ and $4n+8$ where $\mathrm{Cyc}_h$ denotes a $2h$-cycle (so the actual cycle lengths are $2(4n+7)$ and $2(4n+8)$, matching Figure 1 on p. 19, where $n = 1$ uses cycles of lengths $22$ and $24$, and every cycle formed through two chains has length at least $2N + 6 > 2N$), and the first conjunction in his displayed formula $\varphi_n$ has the misprint $1 \leq i < k$ for $1 \leq i \leq k$. The page restricts relation symbols to positive arity, matching the $k$-ary tuples $(a_1, \dots, a_k)$ in Nies's construction (p. 20). In the proof of Theorem 4.3, Nies notes that the same construction defines $\text{F-}L\text{-Structures}$ in the class of finite undirected graphs with at least $3$ vertices (p. 20), and in Corollary 4.5 notes that the graph built from $A$ can be built as a bipartite graph because all cycles and chains used have even length (p. 21).

## Depends on

- [Σₖ-schemes and Σₖ-elementary definability](sigma-k-elementary-definability.md)
- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)

## Proof depends on

None.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 4, proof of Theorem 4.2, pp. 18–20 (including Figure 1, p. 19), proof of Theorem 4.3, p. 20, and Corollary 4.5, p. 21.
