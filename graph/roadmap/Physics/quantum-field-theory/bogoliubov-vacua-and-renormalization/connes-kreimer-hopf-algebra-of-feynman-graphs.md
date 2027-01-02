# Connes–Kreimer Hopf algebra of Feynman graphs

The Connes–Kreimer Hopf algebra is the commutative polynomial algebra on positive-loop one-particle-irreducible Feynman graphs of a quantum field theory, equipped with external structures and graded by loop number. Its coproduct sums over admissible subgraphs $\gamma \subset \Gamma$ and external-structure indices, and its antipode is defined recursively.

**Graphs and external structures (Connes–Kreimer 2000, §2).** Fix a renormalizable quantum field theory (in the paper's main example, scalar $\phi^3$ theory in $D = 6$ dimensions). A **Feynman graph** $\Gamma$ consists of vertices, internal edges and external legs; a connected graph is **one-particle irreducible (1PI)** if it remains connected after deleting any one internal edge. Only 1PI graphs with positive loop number and at least two external legs are generators. Which of them count as divergent in the coproduct is decided by their external legs and not by power counting, as explained below. Vacuum graphs and graphs with one external leg are excluded here, also as subgraphs below, although a one-leg tadpole of $\phi^3$ theory in $D = 6$ is 1PI and superficially divergent of degree $4$. Each such graph $\Gamma$ is equipped with an **external structure** (in §2, specified for two-legged self-energy graphs by an index $i \in \{0, 1\}$, where $i = 0$ denotes nullified external momenta and $i = 1$ denotes the momentum-derivative structure of equation (2), and uniquely fixed for graphs with three or more external legs). The loop number is $L(\Gamma) = I(\Gamma) - V(\Gamma) + \#\{\text{connected components}\}$, where $V(\Gamma)$ and $I(\Gamma)$ are the numbers of vertices and internal edges.

For a 1PI graph $\Gamma$, an **admissible subgraph** $\gamma \subsetneq \Gamma$ is a proper nonempty disjoint union $\gamma = \gamma_1 \cup \cdots \cup \gamma_r$ of positive-loop 1PI subgraphs of $\Gamma$ whose components are allowed by their residue. For the scalar $\phi^3_6$ combinatorial coproduct used here, these are the components with two or three external legs, including after contractions, regardless of improved power counting at mass insertions. For other theories, use the corresponding theory-specific allowed residues and structure labels. This convention is not the same as actual superficial divergence after a contraction (derived): contracting a bubble on an edge of a triangle to the momentum-independent two-legged vertex ($i = 0$) leaves a one-loop graph with three external legs and four propagators, of superficial degree $6 - 8 = -2$, which is still an allowed component of a larger graph. Given a multi-index $i = (i_1, \dots, i_r)$ specifying the external structure on each component $\gamma_k$, the **contracted graph** $\Gamma/\gamma_{(i)}$ is obtained by collapsing each component $\gamma_k$ to a vertex carrying the corresponding external structure, while preserving the external structure of $\Gamma$.

**Definition and Theorem (Connes–Kreimer 2000, §2, equations (3), (6), (30)–(37), Theorem 1).** Let $\mathcal{H}$ be the commutative algebra over $\mathbb{C}$ with linear basis given by all finite disjoint unions of the generators above (equation (3)), with product given by disjoint union and unit $1$ the empty graph $\emptyset$, graded by loop number $L$ (equations (30)–(34)). Define algebra homomorphisms $\varepsilon : \mathcal{H} \to \mathbb{C}$ by $\varepsilon(\emptyset) = 1$ and $\varepsilon(\Gamma) = 0$ for nonempty $\Gamma$, and $\Delta : \mathcal{H} \to \mathcal{H} \otimes \mathcal{H}$ on 1PI generators by equation (6):

$$
\Delta(\Gamma) = \Gamma \otimes 1 + 1 \otimes \Gamma + \sum_{\gamma,\, i} \gamma_{(i)} \otimes \Gamma/\gamma_{(i)} ,
$$

where the sum runs over all proper admissible subgraphs $\gamma = \gamma_1 \cup \cdots \cup \gamma_r \subsetneq \Gamma$ and all admissible external-structure multi-indices $i$, with $\gamma_{(i)}$ read as the product of its components in $\mathcal{H}$. Then:

1. $(\mathcal{H}, \Delta, \varepsilon)$ is a graded, connected, commutative bialgebra: $\Delta$ is coassociative, $\varepsilon$ is a counit, $\Delta$ preserves the loop grading, and the degree-$0$ part is $\mathbb{C} \cdot 1$.
2. $(\mathcal{H}, \Delta)$ is a Hopf algebra (Theorem 1), whose antipode $S$ is the algebra homomorphism determined recursively on 1PI generators by equations (35)–(37):

    $$
    S(\Gamma) = -\Gamma - \sum_{\gamma,\, i} S(\gamma_{(i)})\, \Gamma/\gamma_{(i)} ,
    $$

    where each of $\gamma_{(i)}$ and $\Gamma/\gamma_{(i)}$ has strictly smaller loop number than $\Gamma$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert problem I: the Hopf algebra structure of graphs and the main theorem", *Communications in Mathematical Physics* 210 (2000), 249–273 ([arXiv:hep-th/9912092v1](https://arxiv.org/abs/hep-th/9912092v1)), §2, equations (2)–(3), (6), (30)–(37), and Theorem 1.
- A. Connes and M. Marcolli, *Noncommutative Geometry, Quantum Fields and Motives*, American Mathematical Society Colloquium Publications 55, 2008, Chapter 1 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 26 (not read; unverified).
