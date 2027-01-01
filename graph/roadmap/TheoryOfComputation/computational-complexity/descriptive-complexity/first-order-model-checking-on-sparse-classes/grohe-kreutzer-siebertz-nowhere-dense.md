# Grohe–Kreutzer–Siebertz FO model checking on nowhere dense classes

On every nowhere dense class of graphs, each fixed first-order sentence can be evaluated in time n^{1+ε} for every ε > 0, uniformly with computable parameter dependence on effectively nowhere dense classes; for subgraph-closed classes this is the frontier of tractability.

**Theorem (Grohe, Kreutzer and Siebertz, 2017).** A class $\mathcal C$ of finite graphs is nowhere dense if for every $r \ge 0$ there is $t$ such that the complete graph $K_t$ is not an $r$-shallow minor of any graph in $\mathcal C$; it is effectively nowhere dense if such a $t = t(r)$ is computable from $r$. (i) For every nowhere dense class $\mathcal C$, every $\varepsilon > 0$ and every first-order sentence $\varphi$, there is an algorithm that decides, for $G \in \mathcal C$ with $n$ vertices, whether $G \models \varphi$ in time $O(n^{1+\varepsilon})$ (Theorem 1.1). (ii) If $\mathcal C$ is effectively nowhere dense, there is a single algorithm that, given $\varphi$, a positive rational number $\varepsilon$ and $G \in \mathcal C$, decides $G \models \varphi$ in time $f(\varphi, \varepsilon) \cdot n^{1+\varepsilon}$ for a computable function $f$ (Remark 3.2). (iii) Conversely, as discussed in the paper's introduction, if $\mathcal C$ is closed under taking subgraphs and is not nowhere dense, then first-order model checking on $\mathcal C$ is not fixed-parameter tractable unless $\mathrm{FPT} = \mathrm{W}[1]$.

## Expansion

The algorithm combines Gaifman's locality theorem with a game characterization of nowhere denseness, the splitter game, in which Splitter wins in a bounded number of rounds on neighbourhoods. Model checking recurses on neighbourhoods after deleting the vertex chosen by Splitter, encoding the deleted vertex by colours, and uses sparse neighbourhood covers of small degree to keep the recursion nearly linear. The difference between (i) and (ii) is that the constants obtained from nowhere denseness need not be computable unless the class is effectively nowhere dense.

Key unstated prerequisites needed before this node is ready for formalization:

- The splitter game characterization of nowhere dense classes
- Sparse neighbourhood covers of small degree
- Gaifman's locality theorem and the rank-preserving encoding of deleted vertices by colours

## Depends on

- [Nowhere dense graph classes](../../../../GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/monotone-nowhere-dense-tameness/nowhere-dense-classes.md)

## Proof depends on

- [Gaifman's locality theorem](../finite-model-theory/gaifman-locality-theorem.md)
- [Nowhere dense graph classes](../../../../GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/monotone-nowhere-dense-tameness/nowhere-dense-classes.md)

## Sources

- M. Grohe, S. Kreutzer and S. Siebertz, "Deciding first-order properties of nowhere dense graphs", Journal of the ACM 64(3) (2017), Article 17, [doi:10.1145/3051095](https://doi.org/10.1145/3051095) (Theorem 1.1, Remark 3.2 and Section 1).
