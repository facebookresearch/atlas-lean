# Contracted network along an edge set

Let $G$ be a finite network: a finite vertex set $V$, a finite edge set $E$ in which every edge has its own identity and one or two endpoints, so that loops and parallel edges are allowed, and a positive conductance $c(e)$ on each edge $e$. For $F\subseteq E$, call two vertices equivalent when they are equal or joined by a path all of whose edges lie in $F$. The contracted network $G/F$ has the equivalence classes as its vertices and the same edge set $E$: each edge keeps its identity and its conductance, and each of its endpoints is replaced by its class.

Every edge of $F$ is a loop of $G/F$, and $G/F$ may have further loops and parallel edges even when $G$ has none. For $F=\varnothing$ every class is a single vertex, so $G/\varnothing$ is $G$ with each vertex $v$ renamed $\{v\}$. For a single edge $e$, write $G/e$ for $G/\{e\}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [DOI](https://doi.org/10.1214/aop/1008956321), §2 for graphs with loops and multiple edges, and §4, the paragraph before Proposition 4.2, for the contracted network $G/F$, which identifies vertices joined by edges of $F$, may have loops and multiple edges, and has its edge set identified with that of $G$; authors' copy (version of 27 January 2009): <https://rdlyons.pages.iu.edu/pdf/usf.pdf>, pp. 5 and 11. Describing the vertices of $G/F$ as the classes of vertices joined by paths in $F$ is this definition's convention.
- R. Lyons and Y. Peres, [*Probability on Trees and Networks*](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf), Cambridge University Press, 2016, corrected online version of 8 November 2020, §1.1, p. 2, for multigraphs, the identification $G/K$ of a vertex set $K$ and the contraction $G/e$ of one edge. That book deletes $e$ when contracting it; here every edge is kept, as in the first source.
