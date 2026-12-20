# Admissible paths for generalized binomial edge ideals

Let $G$ be a simple graph on a finite set $V$ with a fixed total order. Write $\pi=(v_0,\ldots,v_r)$ for a walk in $G$, where $r\geq 0$ counts edges. Put $x=v_0$, $y=v_r$ and $S=\{v_i:0<i<r\}$. The walk is an **admissible path** if it satisfies all of the following:

1. The map $i\mapsto v_i$ on $\{0,\ldots,r\}$ is injective and $x<y$.
2. Every member of $S$ is smaller than $x$ or larger than $y$.
3. For each proper subset $T\subsetneq S$ and every listing $w_1,\ldots,w_s$ of its elements without repetition, the sequence $(x,w_1,\ldots,w_s,y)$ is not a walk in $G$.

The third test includes the empty listing when $S$ is nonempty. For a single edge there is no proper subset to test.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [A walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [The vertex list of a walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/vertex-list-of-a-walk.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for injectivity of the position map.
- [Power set of a subset of a fixed set](../../../../SetTheory/sets-functions-relations/power-set.md), for subsets of the internal vertex set.

## Proof depends on

None; this is a definition.

## Sources

- F. Chaudhry and R. Irfan, [*On the generalized binomial edge ideals of generalized block graphs*](https://imar.ro/journals/Mathematical_Reports/Pdfs/2020/3_4/16.pdf), *Mathematical Reports* **22** (72) (2020), nos. 3–4, 381–394, §2, graph convention on p. 382 and Definition 2.1, pp. 383–384, for the endpoint order, distinctness, interior vertices and proper-subset test. The vertices are numbered in their given order.
- J. Rauh, [*Generalized binomial edge ideals*](https://arxiv.org/pdf/1210.7960v1), arXiv:1210.7960v1 (30 October 2012), §1, p. 1, for the finite vertex set; §2, p. 2, for the order and Definition 1(i)–(iii). [Journal version](https://doi.org/10.1016/j.aam.2012.08.009), *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414 (not read; unverified).
