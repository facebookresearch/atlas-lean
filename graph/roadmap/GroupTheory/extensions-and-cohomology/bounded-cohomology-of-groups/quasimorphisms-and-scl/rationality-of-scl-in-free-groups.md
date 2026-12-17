# Calegari's rationality theorem for stable commutator length in free groups

For every free group $F$ and every element $g \in [F, F]$, the stable commutator length $\mathrm{scl}_F(g)$ is a rational number and is computable by a finite-dimensional linear program.

**Theorem (Calegari, 2009).** Let $F$ be a free group. For every element $g \in [F, F]$, the stable commutator length $\mathrm{scl}_F(g)$ is a rational number:

$$
\mathrm{scl}_F(g) \in \mathbb{Q}_{\ge 0}.
$$

Moreover, when $F$ has finite rank, $\mathrm{scl}_F(g)$ is computable in polynomial time in the word length of $g$.

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)

## Proof depends on


- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)
- [Bavard's duality theorem](bavard-duality-theorem.md)
- [Admissible-surface formula for stable commutator length on rational boundaries](admissible-surface-formula-for-scl.md)
- [Realization and Euler cost of balanced polygon weights](polygon-weight-realization.md)

## Expansion

1. Establish the surface normal form used in Sections 3.2–3.4: restrict to monotone admissible maps, then use homotopies, compressions, and boundary compressions to preserve the boundary degrees without increasing $-\chi_-$ and obtain rectangles and marked polygons from the fixed finite list of types. The paper uses polygons of varying sizes; identifying this construction with a trinion or triangle decomposition at fatgraph vertices requires a separate comparison.
2. Use the degree functions from the weight-realization lemma to normalize the degree around each nonempty cyclic word for $g_i^{dq_i}$ to one, where $d$ clears the denominators of the rational chain $C=\sum_i q_i[g_i]$. Prove that minimizing the Euler cost divided by $2d$ on this slice computes $\mathrm{scl}_F(C)$ and that a nonempty normalized slice has a rational minimizing vertex. The extreme-ray formulation uses the cone restricted to weights whose boundary lies on the prescribed ray, rather than an arbitrary extreme ray of the full weight cone. Clear denominators and apply the weight-realization lemma to obtain an extremal surface satisfying $-\chi(S)/(2d\,n(S,b))=\mathrm{scl}_F(C)$, where $n(S,b)$ is the common positive degree around the retained power loops. Account separately for identity summands, which have no nonempty cyclically reduced representative, and for zero boundary data. Sections 3.3–3.4 use rational polyhedral optimization for this step, not linear programming duality.
3. Establish the polynomial-time bound in the input word length using the improved formulation. Finiteness of the polygon list does not give a polynomial bound on its size, and Section 4.1 reports the improvement without giving the proof.

## Sources

- Danny Calegari, *Stable commutator length is rational in free groups*, J. Amer. Math. Soc. 22 (2009), no. 4, 941–961, [DOI 10.1090/S0894-0347-09-00634-1](https://doi.org/10.1090/S0894-0347-09-00634-1); [arXiv:0802.1352v3](https://arxiv.org/abs/0802.1352v3), Section 1 and Section 4.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 4, Theorem 4.24 and Proposition 4.36.
