# Linear and subquadratic isoperimetric characterization of hyperbolic groups

A finitely presented group is word-hyperbolic if and only if its Dehn function is linear, if and only if it admits a Dehn presentation, and if and only if its Dehn function is subquadratic ($o(n^2)$ — the Gromov–Ol'shanskii–Bowditch isoperimetric gap).

Let $G = \langle S \mid R \rangle$ be a finite presentation ($S$ and $R$ finite), and let $\delta_{S, R} : \mathbb{N} \to \mathbb{N}$ denote its Dehn function, sending $n$ to the maximum algebraic area over all words $w \in F(S)$ of length at most $n$ representing $1$ in $G$.

**Theorem (Gromov; Ol'shanskii; Bowditch).** For a finitely presented group $G = \langle S \mid R \rangle$, the following four conditions are equivalent:

1. $G$ is word-hyperbolic.

2. $G$ admits a Dehn presentation on some (equivalently every) non-empty finite generating set.

3. $\delta_{S, R}$ satisfies a **linear isoperimetric inequality**: there exists a constant $C > 0$ such that $\delta_{S, R}(n) \le C n$ for all $n \in \mathbb{N}$.

4. $\delta_{S, R}$ satisfies a **subquadratic isoperimetric inequality** ($\delta_{S, R}(n) = o(n^2)$):

    $$
    \lim_{n \to \infty} \frac{\delta_{S, R}(n)}{n^2} = 0.
    $$

In particular, there is no finitely presented group whose Dehn function is superlinear yet $o(n^2)$ (every non-hyperbolic finitely presented group satisfies $\limsup_{n \to \infty} \delta_{S, R}(n) / n^2 > 0$; for instance $\mathbb{Z}^2$ has quadratic Dehn function $\delta(n) \asymp n^2$).

## Expansion

Decompose the proof into:

1. **Van Kampen's lemma**: equivalence between algebraic area of a null-homotopic word and minimum number of $2$-cells in a planar van Kampen diagram over $\langle S \mid R \rangle$.
2. **Dehn presentation implies linear Dehn function**: each Dehn reduction step uses one relator and strictly shortens the word by at least $1$, bounding the area of $w$ by $|w|$.
3. **Hyperbolic implies Dehn presentation and linear isoperimetric inequality**: cutting an edge loop of length $n$ in a $\delta$-slim Cayley graph, with edges of length $1$, into $O(n)$ loops of perimeter at most $8\delta + 1$, apart from backtracks along single edges. First replace short non-geodesic subpaths with geodesics; this cuts the loop into at most $n$ loops whose perimeter is bounded in terms of $\delta$ alone. Then cut each of these at repeated vertices and along geodesics strictly shorter than both arcs between their endpoints, until only backtracks and isometrically embedded cycles are left. Each cut gives two shorter loops, so the number of pieces is bounded in terms of $\delta$ alone too. An isometrically embedded cycle of length $c$ has $c \le 4\delta$: the midpoint of one half of the cycle has distance $c/4$ from the other half, and the first half forms a geodesic triangle with the two quarters that make up the other half. Relations of length at most two, from a generator that is trivial in $G$ or from two letters that represent the same element of $G$, are handled separately.
4. **Subquadratic isoperimetric inequality implies hyperbolicity (Ol'shanskii 1991; Bowditch 1995)**: a thick geodesic triangle with insize $D$ yields minimal-area van Kampen diagrams whose area grows quadratically in $D$, contradicting $\delta_{S, R}(n) = o(n^2)$.

## Depends on

- [Word-hyperbolic groups](../is-hyperbolic.md)
- [Dehn function of a group presentation](../../../../GroupTheory/free-groups/automorphisms-of-free-groups/dehn-functions-of-automorphism-groups-of-free-gr/dehn-function.md)
- [Dehn presentation](../dehn-presentation.md)
- [Group given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

- [Every word-hyperbolic group has a Dehn presentation on any non-empty finite generating set](../hyperbolic-groups-have-dehn-presentations.md)
- [Equivalence of Rips slim triangles and Gromov four-point hyperbolicity](rips-slim-triangles-equivalence.md)
- [Area of a relation in a group presentation](../../../../GroupTheory/free-groups/automorphisms-of-free-groups/dehn-functions-of-automorphism-groups-of-free-gr/area.md)
- [Dehn function of a group presentation](../../../../GroupTheory/free-groups/automorphisms-of-free-groups/dehn-functions-of-automorphism-groups-of-free-gr/dehn-function.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Section 2.
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Sections 2.3 and 6.8.
- A. Yu. Ol'shanskii, *Hyperbolicity of groups with subquadratic isoperimetric inequality*, International Journal of Algebra and Computation 1 (1991), 281–289, [DOI 10.1142/S0218196791000183](https://doi.org/10.1142/S0218196791000183).
- B. H. Bowditch, *A short proof that a subquadratic isoperimetric inequality implies a linear one*, Michigan Mathematical Journal 42 (1995), 103–107, [DOI 10.1307/mmj/1029005156](https://doi.org/10.1307/mmj/1029005156).
