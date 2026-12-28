# Alon–Roichman closed-walk probability bound

Let $G$ be a finite [group](../../group-basics/group.md) of order $n\ge 2$, and use the random Cayley graph and word assignment of the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md). Let $k\ge 1$ be the number of generators, and let $m\ge 1$ be an integer with $n>2m$. Let $P_{2m}$ be the probability, conditional on the graph, that a random walk of length $2m$ is closed.

Put

$$
L=2m\left(1-\frac{\ln\ln(2m)}{\ln(2m)}\right).
$$

Then, as $m/n\to 0$, the [expected value](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $E(P_{2m})$ over the random graph satisfies

$$
E(P_{2m})
\le
2^{2m}\left(\frac{2}{k}\right)^{m\ln\ln(2m)/\ln(2m)}
+
2^L\left(\frac{m}{k}\right)^{L/2}
+
\frac{1}{n}
+
O\left(\frac{m}{n^2}\right).
$$

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Rotation map of a regular multigraph](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/rotation-map.md): the rotation-map model of a labelled regular multigraph.
- [Adjacency matrix of a rotation map](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/adj-matrix.md): the edge multiplicities of the multigraph.
- [Weight of a finite trajectory from a fixed vertex](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/eulerian-hitting-time/path-mass.md): the walk law on a finite multigraph.
- [Group](../../group-basics/group.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Alon–Roichman short reduced-word bound](alon-roichman-short-reduced-word-bound.md)
- [Alon–Roichman bound for words without a singleton](alon-roichman-no-singleton-word-bound.md)
- [Alon–Roichman singleton-assignment bound](alon-roichman-singleton-assignment-bound.md)
- [Identity probability for a random free word](alon-roichman-free-word-identity-bound.md)

## Proof depends on

- [Alon–Roichman short reduced-word bound](alon-roichman-short-reduced-word-bound.md)
- [Alon–Roichman bound for words without a singleton](alon-roichman-no-singleton-word-bound.md)
- [Alon–Roichman singleton-assignment bound](alon-roichman-singleton-assignment-bound.md)
- [Identity probability for a random free word](alon-roichman-free-word-identity-bound.md)
- [Multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md)
- [Rows of the adjacency matrix sum to the degree](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/adj-matrix-mul-vec-one.md): the common degree.
- [Trajectory weights are normalized](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/eulerian-hitting-time/path-law.md)
- [A diagonal moment counts precisely the returning label sequences](../../../Combinatorics/catalan-numbers-lattice-paths/dyck-paths-lattice-walks/dyck-return-walks/diagonal-count.md): the diagonal-entry formula for the number of returning label sequences.
- [Universal property of the free group on a set](../../free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md): evaluation of a free-group word under an assignment.

## Expansion

- Define the Cayley [multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md) $X(G;x_1,\ldots,x_k)$ of a finite group $G$ with respect to a list $x_1,\ldots,x_k$ of elements of $G$: its vertex set is $G$, and the multiplicity $m(g,h)$ is the number of pairs $(i,\varepsilon)$ with $1\le i\le k$, $\varepsilon\in\{1,-1\}$ and $h=gx_i^{\varepsilon}$, so that every vertex has degree $2k$ (used without proof in Alon and Roichman, 1994, Section 2.1).
- Define the random walk on a finite [multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md) with multiplicity function $m$ in which every vertex $v$ has positive degree $d(v)=\sum_w m(v,w)$: a sequence of vertices $v_0,v_1,\ldots$ in which, given $v_0,\ldots,v_j$, the vertex $v_{j+1}$ is $w$ with probability $m(v_j,w)/d(v_j)$; a walk $v_0,\ldots,v_\ell$ of length $\ell$ is closed when $v_\ell=v_0$ (used without proof in Alon and Roichman, 1994, Section 2.1).
- **Return probability and word evaluation.** For each fixed assignment $(x_1,\ldots,x_k)$ and starting vertex $g$, the probability of being back at $g$ after $2m$ steps equals $\Pr_U(W(x_1,\ldots,x_k)=1_G)$, where $W$ is the reduced form of the uniform word $U$.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, Lemma 1 and equations (2)–(5), [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
