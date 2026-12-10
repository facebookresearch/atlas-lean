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

## Expansion

Split out: (1) extension of $\mathrm{scl}_F$ to rational $1$-chains $C \in B_1(F; \mathbb{Q})$ and the topological characterization via compact oriented admissible surfaces $S$ bounding multiples of $C$ in a thickened graph $K(F, 1)$ (Calegari Chapter 2, Proposition 2.10 and Chapter 4); (2) normal form for admissible surfaces decomposed into finitely many combinatorial piece types (rectangles and trinions/triangles) meeting the vertex cylinders of a fatgraph; (3) the finite-dimensional rational polyhedral cone of nonnegative weights satisfying gluing linear equations, with $-\chi(S)$ a linear functional on the cone; and (4) linear programming duality proving that the minimum is attained at a rational extreme ray, yielding $\mathrm{scl}_F(C) \in \mathbb{Q}$, existence of extremal surfaces attaining $-\chi(S) / (2n(S)) = \mathrm{scl}_F(C)$, and polynomial-time computability (Calegari JAMS 2009; Theorem 4.24 and Proposition 4.36 in *scl*).

## Sources

- Danny Calegari, *Stable commutator length is rational in free groups*, J. Amer. Math. Soc. 22 (2009), no. 4, 941–961, [DOI 10.1090/S0894-0347-09-00634-1](https://doi.org/10.1090/S0894-0347-09-00634-1); [arXiv:0802.1352v3](https://arxiv.org/abs/0802.1352v3), Section 1 and Section 4.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 4, Theorem 4.24 and Proposition 4.36.
