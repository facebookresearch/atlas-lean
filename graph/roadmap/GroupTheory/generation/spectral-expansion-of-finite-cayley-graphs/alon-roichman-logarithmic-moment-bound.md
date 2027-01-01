# Alon–Roichman logarithmic moment bound

Fix constants $b,c>0$. For the random Cayley graph of the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), let the [group](../../group-basics/group.md) $G$ have order $n$, let $k=c\log_2 n$ be the number of generators, and choose positive integral moments $m$ with

$$
2m\sim \frac{\ln n}{b}
\qquad (n\to\infty).
$$

Let $|\mu_1^*|$ denote the largest absolute [eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of the normalized adjacency matrix on the orthogonal complement of the constant vector. Then the [expected value](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $E(|\mu_1^*|)$ over the random graph satisfies

$$
E(|\mu_1^*|)
\le
(1+o(1))
\left[
e^b\left(\frac{\ln 4}{cb}\right)^{1/2}
+
e^{-b}
\right].
$$

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Group](../../group-basics/group.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Alon–Roichman trace-method reduction](alon-roichman-trace-method-reduction.md)
- [Alon–Roichman closed-walk probability bound](alon-roichman-closed-walk-probability-bound.md)
- [Multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md)
- [Alon–Roichman moment contribution of short and no-singleton words](alon-roichman-short-and-no-singleton-moment-contribution.md)

## Expansion

- Define the Cayley [multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md) $X(G;x_1,\ldots,x_k)$ of a finite group $G$ with respect to a list $x_1,\ldots,x_k$ of elements of $G$: its vertex set is $G$, and the multiplicity $m(g,h)$ is the number of pairs $(i,\varepsilon)$ with $1\le i\le k$, $\varepsilon\in\{1,-1\}$ and $h=gx_i^{\varepsilon}$, so that every vertex has degree $2k$ (used without proof in Alon and Roichman, 1994, Section 2.1).
- Define the adjacency matrix of a finite [multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md) on a vertex set $V$ with multiplicity function $m$: the $V\times V$ matrix whose $(v,w)$ entry is $m(v,w)$ (used without proof in Alon and Roichman, 1994, Section 2.1).
- [Alon–Roichman moment contribution of short and no-singleton words](alon-roichman-short-and-no-singleton-moment-contribution.md) supplies both root estimates for $A$ and $B$ and the resulting bound on their combined limit superior at logarithmic moment order (Alon and Roichman, 1994, Section 2.1, equations (3)–(4) and the closing calculation in the proof of Theorem 1).
- Combine the root estimates with the [trace-method reduction](alon-roichman-trace-method-reduction.md) and the [singleton-assignment bound](alon-roichman-singleton-assignment-bound.md) to account for the $e^{-b}$ term in the final estimate (Alon and Roichman, 1994, Section 2.1, equations (1) and (5) and the closing calculation in the proof of Theorem 1).

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, end of the proof of Theorem 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203). Open copy: the authors' posted version, [exp1.pdf](https://www.tau.ac.il/~nogaa/PDFS/exp1.pdf).
