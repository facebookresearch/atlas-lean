# Strictly antitone row labels in the path formula

Let $\pi=(v_0,\ldots,v_r)$ be an admissible path in a finite totally ordered simple graph, with $x=v_0<y=v_r$. Let $d>1$ be an integer and let $\kappa:\{0,\ldots,r\}\to\{1,\ldots,d\}$ label the positions. The path formula uses **strictly $\pi$-antitone** labels. Its weak comparisons are those of $\pi$-antitonicity. For the endpoint rows the formula uses the ordered pair

$$
(\kappa(r),\kappa(0))
$$

in the minor, with the row at $y$ first. The row pairs indexing the minors have the convention $1\le k<l\le d$.

## Depends on

- [Admissible paths for generalized binomial edge ideals](admissible-path.md)
- [Ideal of 2-minors of a matrix](../two-minors-ideal.md), for the row pair in the minor.
- [A walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [The vertex list of a walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/vertex-list-of-a-walk.md)
- [Antitone row labels along a path](antitone-row-labels.md)

## Proof depends on

None; this is a definition.

## Expansion

Check the exact definition of strictness against a published text. In particular, verify that $\kappa(0)>\kappa(r)$ is the only strict test added to the weak comparisons, as in Rauh’s arXiv Definition 1. Chaudhry and Irfan use the term in the basis formula but do not state that equivalence separately.

## Sources

- F. Chaudhry and R. Irfan, [*On the generalized binomial edge ideals of generalized block graphs*](https://imar.ro/journals/Mathematical_Reports/Pdfs/2020/3_4/16.pdf), *Mathematical Reports* **22** (72) (2020), nos. 3–4, 381–394, §2, p. 382, row convention $k<l$ for the minors; p. 384, the weak comparison and the basis display with the reversed endpoint rows and the strict antitonicity condition.
- J. Rauh, [*Generalized binomial edge ideals*](https://arxiv.org/pdf/1210.7960v1), arXiv:1210.7960v1 (30 October 2012), §1, p. 1, for the row count; §2, Definition 1, p. 2, the strict endpoint condition just after the displayed implication. [Journal version](https://doi.org/10.1016/j.aam.2012.08.009), *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414 (not read; unverified).
