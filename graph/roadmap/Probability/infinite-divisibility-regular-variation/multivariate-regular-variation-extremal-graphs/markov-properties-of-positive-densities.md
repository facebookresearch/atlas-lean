# Markov properties of positive densities on decomposable graphs

These are the classical density and graph facts used for the ordinary Markov properties of the single-exceedance vectors. In the probabilistic statements, $V$ is finite and nonempty. For each $i \in V$, let $\mathcal{X}_i$ be a Borel subset of $\mathbb{R}$, and let $X = (X_i)_{i \in V}$ have a positive continuous density $f$ on $\prod_{i \in V}\mathcal{X}_i$ with respect to the product of the restricted Lebesgue measures. Write $f_I$ for a marginal density of $X_I = (X_i)_{i \in I}$, with $f_{\emptyset}=1$. All density equalities below are almost everywhere for the corresponding product measure.

1. **Factorization criterion.** For pairwise disjoint $A, B, C \subseteq V$ with $A \cup B \cup C = V$ and $A,C$ nonempty, $X_A$ and $X_C$ are conditionally independent given $X_B$ if and only if $f(x) \, f_B(x_B) = f_{A \cup B}(x_{A \cup B}) \, f_{B \cup C}(x_{B \cup C})$, and if and only if $f(x) = g(x_{A \cup B}) \, h(x_{B \cup C})$ for measurable nonnegative factors $g$ and $h$. When $B=\emptyset$, this is ordinary independence.
2. **Markov properties.** Let $G$ be an undirected graph on $V$. The pairwise Markov property requires conditional independence of each distinct nonadjacent pair given all other coordinates. The global Markov property requires conditional independence of $X_A$ and $X_C$ given $X_B$ whenever $A,B,C$ are disjoint, $A$ and $C$ are nonempty, and $B$ separates $A$ from $C$ in $G$. A density that factorizes as a product of measurable nonnegative functions of the cliques satisfies the global Markov property. Conversely, under the positive continuous density hypothesis, the pairwise Markov property implies such a factorization (Hammersley–Clifford). The pairwise and global properties are then equivalent.

The following graph facts do not assume a density.

3. **Running-intersection orderings.** Every connected [decomposable graph](decomposable-graph-running-intersection.md) admits a running-intersection ordering of its cliques. Let $C_1, \dots, C_m$, with $m \ge 2$, be such an ordering, and let $D_2, \dots, D_m$ be its separators. Then $D_m$ separates $C_m \setminus D_m$ from $(C_1 \cup \dots \cup C_{m-1}) \setminus D_m$, and $C_1, \dots, C_{m-1}$ is an ordering with the running intersection property of the cliques of the connected decomposable subgraph induced on $C_1 \cup \dots \cup C_{m-1}$. In a tree, the cliques are the edges and the separators are single vertices.

## Depends on

- [Decomposable graphs and running-intersection orderings of cliques](decomposable-graph-running-intersection.md)
- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Regular conditional distribution (measure-valued family)](../../foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Almost everywhere with respect to a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)

## Proof depends on

- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Expansion

Give separate pages for the three facts. For the density results, keep the almost-everywhere version of the criterion, specify how the conditional laws are compared when a marginal vanishes or is infinite on an exceptional set, and distinguish the implication from factorization from the positive-density converse. The [finite-state theorem](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-global-markov-of.md) concerns discrete state spaces. State the final-clique and running-intersection reductions independently of the densities.

## Sources

- R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2023, [version of 12 November 2023](https://www.stats.ox.ac.uk/~evans/gms/lecturenotes_23.pdf): Definition 2.2 and Theorem 2.4, pp. 7–8, with the note on almost-everywhere statements on p. 6 (item 1); Definitions 4.4 and 4.6, p. 19, Theorem 4.10, p. 20, and Theorem 4.11 with the summary after it, p. 21 (item 2); Theorem 4.20, p. 23, and the proof of Theorem 4.24, pp. 24–25 (item 3).
- M. Drton and M. H. Maathuis, *Structure learning in graphical modeling*, Annual Review of Statistics and Its Application 4 (2017), 365–393, [DOI:10.1146/annurev-statistics-060116-053803](https://doi.org/10.1146/annurev-statistics-060116-053803); read in [arXiv:1606.02359v1](https://arxiv.org/abs/1606.02359v1), Section 2.1, pp. 4–5: the equivalence of the pairwise and global Markov properties for a positive and continuous Lebesgue density, and Theorem 2.1 (Hammersley–Clifford) for a positive density with respect to a product measure (item 2).
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 2.3, p. 7, for the product of real coordinate spaces, the positive continuous density and the ordinary conditional-independence and Markov statements (Eqs. 13–15); Appendix A, p. 26, and the proof of Theorem 1, p. 30 (item 3); Section 4.1, p. 11 (trees).
- S. Engelke and J. Ivanovs, *Sparse structures for multivariate extremes*, Annual Review of Statistics and Its Application 8 (2021), 241–270, [DOI:10.1146/annurev-statistics-040620-041554](https://doi.org/10.1146/annurev-statistics-040620-041554); read in [arXiv:2004.12182v2](https://arxiv.org/abs/2004.12182v2), Section 6.2.2 (trees).
