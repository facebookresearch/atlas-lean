# Connes–Kreimer Hopf algebra of Feynman graphs

The Connes–Kreimer Hopf algebra is the commutative polynomial algebra on one-particle-irreducible Feynman graphs, graded by loop number. Its coproduct sums over divergent subgraphs $\gamma \subset \Gamma$ the terms $\gamma \otimes \Gamma/\gamma$, where $\Gamma/\gamma$ contracts each component of $\gamma$ to a vertex, and its antipode is given recursively.

**Graphs (scalar $\phi^3$ theory in dimension $6$).** A **Feynman graph** $\Gamma$ consists of a finite nonempty set of vertices, a finite set of internal edges (each joining two vertices, loops and multiple edges allowed) and a finite set of external legs (each attached to one vertex), such that every vertex has valence $2$ or $3$, counting internal edge ends and external legs. Write $V(\Gamma)$, $I(\Gamma)$, $E(\Gamma)$ for the numbers of vertices, internal edges and external legs, and $L(\Gamma) = I(\Gamma) - V(\Gamma) + \#\{\text{connected components}\}$ for the loop number. A connected graph is **one-particle irreducible (1PI)** if it stays connected after deleting any one internal edge. Its **superficial degree of divergence** is $\omega(\Gamma) = 6 - 2E(\Gamma)$; this equals $6L(\Gamma) - 2I(\Gamma)$ when all vertices are trivalent, and a bivalent vertex is a mass or kinetic counterterm insertion of weight $2$. Let $\mathcal{G}$ be the set of isomorphism classes of connected 1PI graphs with $L(\Gamma) \ge 1$ and $E(\Gamma) \in \{2, 3\}$, the **superficially divergent** ones.

For $\Gamma \in \mathcal{G}$, an **admissible subgraph** is a subgraph $\gamma$, given by a set of internal edges of $\Gamma$ together with their end vertices, whose connected components $\gamma_1, \dots, \gamma_r$ ($r \ge 1$) are pairwise vertex-disjoint and each lie in $\mathcal{G}$ when given as external legs the remaining edge ends and legs of $\Gamma$ at their vertices; it is **proper** if $\gamma \ne \Gamma$. The **quotient** $\Gamma/\gamma$ is obtained by contracting each $\gamma_i$ to a single vertex of valence $E(\gamma_i)$; it lies in $\mathcal{G}$, with $E(\Gamma/\gamma) = E(\Gamma)$ and $L(\Gamma/\gamma) = L(\Gamma) - \sum_i L(\gamma_i)$.

**Definition (Connes–Kreimer 2000).** Let $\mathcal{H}_{\mathrm{FG}} = \mathbb{Q}[\mathcal{G}]$ be the free commutative $\mathbb{Q}$-algebra on $\mathcal{G}$, with unit $1$ (the empty graph), graded by $\deg \Gamma = L(\Gamma)$ extended additively to monomials; a monomial $\gamma_1 \cdots \gamma_r$ is identified with the disjoint union of its factors. Define algebra homomorphisms $\varepsilon : \mathcal{H}_{\mathrm{FG}} \to \mathbb{Q}$ by $\varepsilon(\Gamma) = 0$ for $\Gamma \in \mathcal{G}$, and $\Delta : \mathcal{H}_{\mathrm{FG}} \to \mathcal{H}_{\mathrm{FG}} \otimes \mathcal{H}_{\mathrm{FG}}$ on generators by

$$
\Delta(\Gamma) = \Gamma \otimes 1 + 1 \otimes \Gamma + \sum_{\gamma} \gamma \otimes \Gamma/\gamma ,
$$

the sum running over all proper admissible subgraphs $\gamma$ of $\Gamma$, with $\gamma = \gamma_1 \cdots \gamma_r$ read as a monomial. Then:

1. $(\mathcal{H}_{\mathrm{FG}}, \Delta, \varepsilon)$ is a commutative bialgebra: $\Delta$ is coassociative, $(\Delta \otimes \mathrm{id})\Delta = (\mathrm{id} \otimes \Delta)\Delta$, and $\varepsilon$ is a counit.
2. It is graded and connected: $\Delta$ preserves the loop grading and the degree-$0$ part is $\mathbb{Q} \cdot 1$.
3. Hence it is a Hopf algebra, with antipode the algebra homomorphism $S$ determined on generators by the recursion

    $$
    S(\Gamma) = -\Gamma - \sum_{\gamma} S(\gamma)\, \Gamma/\gamma ,
    $$

    over the same proper admissible subgraphs, where $S(\gamma_1 \cdots \gamma_r) = S(\gamma_1) \cdots S(\gamma_r)$ involves only graphs of loop number less than $L(\Gamma)$.

The same construction applies to other renormalizable theories, with the vertex and edge types and the degree $\omega$ of that theory.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert problem I: the Hopf algebra structure of graphs and the main theorem", *Communications in Mathematical Physics* 210 (2000), 249–273 ([arXiv:hep-th/9912092v1](https://arxiv.org/abs/hep-th/9912092v1)), §2, equation (3), Theorem 1 and Theorem 2.
- A. Connes and M. Marcolli, *Noncommutative Geometry, Quantum Fields and Motives*, American Mathematical Society Colloquium Publications 55, 2008, Chapter 1 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 26 (not read; unverified).
