# Empty interior of graph-directed self-affine sets is undecidable

No algorithm decides whether an attractor of a graph-directed iterated function system of affine maps with rational coefficients has empty interior, already for two-dimensional systems on a graph with three vertices.

**Graph-directed iterated function systems.** A $d$-dimensional *graph-directed iterated function system* (GIFS) is a finite directed [multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/cycle-continuous-maps/fgraph.md), loops and parallel edges allowed, with vertex set $\mathcal Q$ in which every vertex has at least one outgoing edge, and each edge $e$ is labeled by a contracting map $f_e:\mathbb R^d\to\mathbb R^d$, that is, one with $\|f_e(x)-f_e(y)\|\le c\|x-y\|$ for some $c<1$. Its *attractors* are the unique nonempty [compact](../../../Topology/topological-spaces/compact-space.md) sets $(X_q)_{q\in\mathcal Q}$ with

$$
X_q=\bigcup_{r\in\mathcal Q}\ \bigcup_{e\in E_{q,r}}f_e(X_r)\qquad(q\in\mathcal Q),
$$

where $E_{q,r}$ is the set of edges from $q$ to $r$. Without the outgoing-edge condition a vertex with no outgoing edge would make the right-hand side empty, and no family of nonempty sets would satisfy the equations. A graph with one vertex gives an ordinary iterated function system and its attractor. The GIFS is *affine* when every $f_e$ is an affine map, and its attractors are then self-affine sets.

**Theorem (Jolivet and Kari).** It is undecidable, given a $d$-dimensional affine GIFS whose maps have rational coefficients and a vertex $q$, whether $X_q$ has empty interior; this remains undecidable for $2$-dimensional GIFS on graphs with $3$ vertices (Theorem 4.2).

The source also proves that it is undecidable whether $X_q=[0,1]^d$, with the same restriction to $2$-dimensional GIFS on $3$ vertices (Theorem 4.1). Both problems remain undecidable for GIFS whose maps have diagonal linear parts whose diagonal entries are negative powers of integers (Remark 4.3). It is likewise undecidable, given two vertices $q$ and $r$, whether $X_q\cap X_r$ has empty interior (Remark 4.4). For ordinary affine iterated function systems (one vertex) the source leaves the question open (Section 5).

## Depends on

- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Attractor of an iterated function system](../hausdorff-dimension-of-self-similar-sets/is-attractor.md)
- [Multigraphs with loops and parallel edges](../../../GraphTheory/algebraic-graph-theory/part-01/cycle-continuous-maps/fgraph.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Prefix Post correspondence is undecidable](prefix-post-correspondence-undecidable.md)
- [State universality for multi-tape automata is undecidable](tape-state-universality-undecidable.md)
- [Affine graph-directed system of a multi-tape automaton](automaton-affine-gifs.md)
- [Accepted digit expansions describe two-tape attractors](two-tape-attractor-coding.md)

## Expansion

The affine construction and the two-tape coding proposition identify $X_q$ with the points having at least one expansion accepted from $q$. The remaining geometric steps are the two equivalences of Proposition 3.7: $q$ is universal if and only if $X_q=[0,1]^d$, and $q$ admits a universal prefix if and only if $X_q$ has nonempty interior. Here a universal prefix is a finite word over the product alphabet such that every infinite continuation is accepted from $q$. These equivalences require more than the coding proposition: a rejected configuration has a finite prefix all of whose continuations are rejected, and within that prefix one can choose an expansion unique to its point. The interior equivalence also uses that the images of configurations beginning with a fixed prefix are products of base intervals.

Lemma 2.3 supplies prefix-PCP undecidability from ordinary PCP, and Theorem 2.5 supplies state-universality undecidability for two tapes and three states. The remaining computational step is Theorem 2.6: deciding whether a specified state has any universal prefix is undecidable already for two tapes and three states. Its proof modifies the reduction of Theorem 2.5 and uses a finite-extension argument to eliminate accepting runs. The automata in both reductions have an outgoing transition at every state: the matching transitions suffice in Theorem 2.5, and the reset transitions suffice in Theorem 2.6. For Theorem 2.5, feeding the reduction the instances produced by Lemma 2.3 also guarantees at least two index symbols; the second tape has at least two symbols because it includes a fresh marker. In Theorem 2.6 the added symbols give both tapes at least two symbols. These checks ensure that the reductions fall within the hypotheses of the affine construction.

## Sources


- T. Jolivet and J. Kari, "Undecidable properties of self-affine sets and multi-tape automata", in *Mathematical Foundations of Computer Science 2014 (MFCS 2014)*, Lecture Notes in Computer Science 8634, pp. 352–364, Springer, 2014, doi:[10.1007/978-3-662-44522-8_30](https://doi.org/10.1007/978-3-662-44522-8_30); read in arXiv:1401.0705v2 ([arXiv](https://arxiv.org/abs/1401.0705v2)), whose numbering is used: the definition of GIFS in Section 1, Lemma 2.3 and Theorems 2.5 and 2.6 in Section 2, Definition 3.1 and Propositions 3.3 and 3.7 in Section 3, Theorems 4.1 and 4.2 and Remarks 4.3 and 4.4 in Section 4, and the open one-vertex question in Section 5.
