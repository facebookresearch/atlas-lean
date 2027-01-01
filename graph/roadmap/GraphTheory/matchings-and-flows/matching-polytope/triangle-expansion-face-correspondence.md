# Face correspondence under triangle expansion

Let $G$ be a finite loopless multigraph with a perfect matching and a vertex $v$ of degree exactly three, counting labelled edges. Label the three incident edges $e_i$ by $i\in\mathbb Z/3$. Replace $v$ by tips $v_i$, attaching $e_i$ at $v_i$ and placing a new edge $g_i$ between $v_{i+1}$ and $v_{i+2}$. If $P_G,P_H$ are the two perfect-matching polytopes, let $Q$ be the part of $P_H$ where the sum on the cut of the triangle is one. Define $f$ on all old-edge vectors by preserving old coordinates and setting $f(x)_{g_i}=x_{e_i}$. There is such a labelling for which $f(P_G)=Q$, $Q$ is convex and extreme in $P_H$, restriction to old coordinates is a left inverse on all vectors and a right inverse on $Q$, $f$ sends the all-$1/3$ vector to the all-$1/3$ vector, and for every $x\in P_G$ the minimal face of $P_H$ containing $f(x)$ is the image of the minimal face of $P_G$ containing $x$. Here a minimal face is the intersection of the convex extreme subsets of the polytope containing the point.

## Remarks

In the source (OpenAI), a graph is finite, undirected and loopless, parallel edges are distinguished both as coordinates and as choices in a matching, and $P(G)$ is the convex hull of the indicator vectors of the perfect matchings of $G$ (Section 1); the minimal face at $x$ is the smallest face of $P(G)$ containing $x$ (Section 1.2), which for a polytope is the intersection of its convex extreme subsets containing $x$, the minimal face of this page.

Lemma 5.1, with the construction of Section 5.1, states the correspondence for the given labelling $e_1, e_2, e_3$ of the three edges, so for every labelling rather than for some; the statement above, for some labelling, follows from it, since every labelling gives some labelling. With $v$ replaced by a triangle on new vertices $t_1, t_2, t_3$, $e_i = vu_i$ reattached to $t_iu_i$, $f_i$ the triangle edge opposite $t_i$ and $T = \{t_1, t_2, t_3\}$, it says that $Q_T = \{y \in P(G') : y(\delta(T)) = 1\}$ is a face of $P(G')$ affinely isomorphic to $P(G)$, under the map that keeps the coordinate of every old edge and sets $y_{f_i} = y_{e_i}$, whose inverse, by its proof, is restriction to the old edges; that if $x \in P(G)$ has every coordinate $1/3$, so does its image; and that the isomorphism maps the minimal face at $x$ onto the minimal face at its image.

The source is an unrefereed preprint.

## Proof outline

Prove these prerequisites in that order; separate the coordinate restriction identities from minimal-face transport. The all-$1/3$ assertion is conditional on input coordinates, not membership in the polytope.

- Perfect-matching bijection for the active cut, cut mass at least one for every matching, and transport of minimal faces through this face.

## Sources

- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, unrefereed preprint dated 23 September 2026, [main.pdf](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf): Section 1 (graphs and the perfect-matching polytope), Section 1.2 (minimal faces) and Section 5.1 (the triangle expansion and Lemma 5.1).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
