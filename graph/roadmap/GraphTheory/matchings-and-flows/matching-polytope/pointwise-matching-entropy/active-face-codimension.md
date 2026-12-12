# Sharp active-face codimension bound for perfect matchings

Let $G$ be a finite loopless multigraph on $2m$ vertices with $m\ge 1$, and let $x$ be in the labelled perfect-matching polytope. Write $S=\{e:x_e>0\}$. For a vertex set $A$, let $\delta(A)$ be the set of labelled edges with exactly one endpoint in $A$. In $\mathbb R^S$ let $T_x$ consist of the directions $d$, extended by zero off $S$, satisfying

$$
\sum_{e\text{ incident to }v}d_e=0\qquad\text{for every vertex }v,
$$

and

$$
\sum_{e\in\delta(A)}d_e=0\qquad\text{whenever }|A|\text{ is odd and }\sum_{e\in\delta(A)}x_e=1.
$$

Then $\dim(\mathbb R^S/T_x)+2\le 3m$. The ambient dimension here is the number of **positive edge labels**, not the total number of edges or the dimension of the full matching polytope.

## Depends on

- [Edges incident to a vertex](../../../graph-families-and-operations/finite-multigraphs/incident.md)
- [Labelled perfect matching polytope](../labelled-perfect-matching-polytope.md)

## Proof depends on

- [Edmonds' perfect matching polytope theorem](../perfect-matching-polytope-eq.md), in its labelled multigraph form.

## Proof outline

First apply Edmonds' degree and odd-cut characterization to labelled edges. To pass from the simple-graph theorem to this form, add the weights on each set of parallel labels, choose a matching in the resulting simple graph with these aggregate marginals, and then choose the label for each selected pair in proportion to its weights. A pair of aggregate weight zero is never selected. Both the degree and cut sums are unchanged by aggregation.

If no tight odd cut has at least three vertices on both sides, the vertex equations suffice. For two vertices only one independent equation remains. Otherwise form two graphs, each contracting the opposite side of the tight cut to one vertex and retaining the crossing labels. For directions satisfying the two induced systems, sufficiently small perturbations in either sign give feasible marginals on both contracted graphs by Edmonds' theorem. Each contracted matching uses exactly one crossing label, and both laws give that label the same distribution. Sample the label first and draw the two matchings from their laws conditioned on using it. Glue them by keeping both sets of internal edges and one copy of the chosen crossing edge. This preserves the perturbed marginals and shows that the compatible directions satisfy the original system.

The two induced systems share the nonzero cut equation, saving one in the sum of their codimensions. Both contracted graphs have even order and fewer vertices, and their vertex counts sum to the original count plus two. Induction gives the inequality.

## Sources

- OpenAI, [`faceSpace` and `faceCodimension`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/Face.lean#L47-L73); [Edmonds' characterization on labelled edges](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/Polytope.lean#L372-L375); [compatible directions on the two sides](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/Face.lean#L142-L169); [`couple_laws`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/Contraction.lean#L253-L282); [shared cut equation and `sharp_face_rank`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/SharpRank.lean#L91-L198), used by the checked lower bound.
- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, [Lemmas 2.1 and 2.3 and Proposition 2.4](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf) (unrefereed manuscript).
