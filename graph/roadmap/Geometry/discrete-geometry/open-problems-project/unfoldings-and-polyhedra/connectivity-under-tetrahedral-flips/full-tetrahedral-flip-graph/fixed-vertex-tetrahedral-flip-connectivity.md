# Connectivity of the fixed-vertex tetrahedral flip graph

**Question as posed (TOPP 28).** Let $A\subset\mathbb R^3$ be a finite point set with three-dimensional convex hull and no four points coplanar. Form a graph whose nodes are geometric tetrahedralizations of $\operatorname{conv}(A)$ with vertex set exactly $A$. Two nodes are adjacent if one is obtained from the other by a geometric 2-to-3 or 3-to-2 flip. Is this graph always connected?

Equivalently, can any two such tetrahedralizations be joined by a finite sequence of valid geometric replacements, keeping the coordinates and every site of $A$ fixed and present in all intermediate tetrahedralizations? The graph includes tetrahedralizations that are not regular. A change of abstract incidences is not enough unless the geometric tetrahedra on both sides fill the same local region and the result is a geometric tetrahedralization.

Posed by Edelsbrunner, Preparata and West (1990) and Joe (1991), as recorded in The Open Problems Project, Problem 28. TOPP lists it as open (entry last revised 22 December 2008; read 9 December 2026).

Partial result: "We prove that every configuration of four through eight points in three-dimensional space, with no four points coplanar, has a connected full geometric flip graph under $2 \leftrightarrow 3$ flips." (Khoury, arXiv:2609.14797v2 (29 November 2026), a preprint.)

## Depends on

- [General position of affine points](../../../../part-01/convex-and-general-position-of-point-sets/is-general-position.md), for the no-four-coplanar hypothesis.
- [Five-point circuits and fixed-vertex tetrahedral flips](five-point-circuits-for-tetrahedral-flips.md), for the local moves used to define adjacency.

## Proof depends on

The connectivity question does not assume an answer.

## Remarks

The [fixed-vertex flip connectivity theorem for regular triangulations](../fixed-vertex-flip-connectivity-for-regular-triangulations.md) joins regular triangulations by paths through regular triangulations only; it does not answer this question, whose graph also contains tetrahedralizations that are not regular. A positive theorem for only a restricted class of point sets or tetrahedralizations does not answer the full question. Likewise, the existence of a disconnected flip graph does not by itself imply an [isolated tetrahedralization](isolated-fixed-vertex-tetrahedralizations.md).

## Sources

- [The Open Problems Project, problem 28](https://topp.openproblem.net/p28), the geometric connectivity question.
- M. Khoury, *Flip graphs for eight points in three dimensions are connected*, [arXiv:2609.14797v2](https://arxiv.org/abs/2609.14797v2) (29 November 2026), abstract. The source is a preprint; no published version is listed.
