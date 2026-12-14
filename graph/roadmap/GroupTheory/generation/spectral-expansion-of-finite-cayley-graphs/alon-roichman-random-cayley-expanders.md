# Alon–Roichman theorem on random Cayley graph expanders

For every real $\delta\in(0,1)$, there exists a constant $c(\delta)>0$ such that the following holds for every finite group $G$ of order $n=|G|\ge 2$. Let $k=\lceil c(\delta)\log_2 n\rceil$, draw $g_1,\ldots,g_k\in G$ independently and uniformly at random, and let $X(G,S)$ be the $2k$-regular undirected Cayley multigraph with symmetric multiset
$S=\{g_1,g_1^{-1},\ldots,g_k,g_k^{-1}\}$.

Writing $\lambda(X(G,S))$ for the largest absolute value of an eigenvalue of its normalized adjacency matrix on $\mathbf{1}^{\perp}$, where $\mathbf{1}$ is the constant vector, one has

$$
E[\lambda(X(G,S))]\le 1-\delta.
$$

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)

## Proof depends on

- [Alon–Roichman trace-method reduction](alon-roichman-trace-method-reduction.md)
- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Alon–Roichman closed-walk probability bound](alon-roichman-closed-walk-probability-bound.md)
- [Alon–Roichman logarithmic moment bound](alon-roichman-logarithmic-moment-bound.md)
- The choice of $b,c$ for a fixed $\delta$, at the end of Alon–Roichman, Section 2.1.

## Expansion

- Resolve [Identity probability for a random free word](alon-roichman-free-word-identity-bound.md), the Fact whose proof Alon–Roichman cites as [BS] or [Lu], Section 4.5. This remains an open dependency of Lemma 1 and the moment bound.
- Resolve the first-occurrence exposure estimate and the group-assignment sampling convention in the linked probability bounds.
- Identify the relationship between the statement's independent uniform generators and symmetric multigraph and the source's set of random elements and unordered-edge Cayley graph of degree $|S\cup S^{-1}|\le 2|S|$. Specify the multigraph's loop and multiplicity conventions. The source passages do not establish an identification of these models.
- Supply the rounding and finite-order argument needed for $k=\lceil c(\delta)\log_2 n\rceil$ and every $n\ge 2$. Section 2.1 omits floor and ceiling signs when not crucial and concludes with an asymptotic moment choice. Preserve Theorem 1's strict inequality in any statement of the source's result; the displayed inequality above retains this page's multigraph formulation.

## Remarks

The source's claims beyond the statement above.

> Theorem 1: For every $1 > \delta > 0$ there is a $c(\delta) > 0$ such that the following holds. Let $G$ be a group of order $n$ and let $S$ be a set of $c(\delta) \log_2 n$ random elements of $G$. Then
>
> $$
> E(|\mu^*_1[X(G, S)]|) < 1 - \delta.
> $$

Alon–Roichman, Theorem 1 (open copy, printed p. 1).

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Theorem 1 and Section 2.1, Lemma 1 and equations (1)–(5), [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203). Open copy: the authors' posted version, [exp1.pdf](https://www.tau.ac.il/~nogaa/PDFS/exp1.pdf); page numbers marked "open copy, printed p." refer to it.
- A. Naor, *On the Banach-space-valued Azuma inequality and small-set isoperimetry of Alon–Roichman graphs*, Combin. Probab. Comput. 21(4) (2012), 623–634, [DOI: 10.1017/s0963548311000757](https://doi.org/10.1017/s0963548311000757).
