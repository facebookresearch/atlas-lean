# Haah's cubic code: a three-dimensional local stabilizer code without string logical operators

Haah constructed translation-invariant CSS codes on the cubic lattice, with two qubits per site and one $X$-type and one $Z$-type cube generator, whose distance on the periodic $L \times L \times L$ lattice is at least $L$ and which admit no arbitrarily long non-trivial logical string segments of bounded width.

**Theorem (Haah, 2011).** Let Code 1 be the following CSS stabilizer code on $\mathbb{Z}^3$ or on the periodic lattice $\mathbb{Z}_L^3$, with two qubits at each site. For every unit cube there is one $Z$-type generator acting on the two qubits of each of its eight corners by the corner operators $(A, B, C, D, A', B', C', D') = (ZI, ZZ, IZ, ZI, IZ, II, ZI, IZ)$, with the corner labels of the source's Figure 1 (primed corners are body-opposite to unprimed ones), and one $X$-type generator obtained from the $Z$-type one by inversion through the centre of the cube and replacing $Z$ by $X$ (the source's equation (8)).

1. (Distance and degeneracy.) On $\mathbb{Z}_L^3$ with $L \ge 2$, the code distance satisfies $d(L) \ge L$, and the number $k(L)$ of encoded qubits satisfies $2 \le k(L) \le 4L$.
2. (No string logical operators.) On the infinite lattice $\mathbb{Z}^3$, a logical string segment of width $w$ is a triple $(O, \Omega_1, \Omega_2)$ of a Pauli operator $O$ of finite support and two congruent cubes $\Omega_1, \Omega_2$ of $w^3$ sites (the anchors) such that every stabilizer generator acting as the identity on both anchors commutes with $O$; its length is the $\ell^1$-length of the displacement from $\Omega_2$ to $\Omega_1$. Call two sites adjacent if some stabilizer generator acts non-trivially on both. The segment is connected if some $p_1 \in \Omega_1$ and $p_2 \in \Omega_2$ are joined by a chain of adjacent sites in $\operatorname{supp}(O) \cup \{p_1, p_2\}$, and non-trivial if every segment $(O', \Omega_1, \Omega_2)$ with $O'$ obtained from $O$ by multiplying finitely many stabilizer generators is connected. Then for every $w$ the lengths of non-trivial logical string segments of width $w$ are bounded: $\varphi(w) < \infty$, where $\varphi(w)$ is their supremum.

Part 2 is a statement on the infinite lattice about segments between anchors; part 1 is a statement about the periodic finite lattices. The source's exact formulae for $k(L)$ as functions of divisibility properties of $L$ (its Table II) were verified numerically for $2 \le L \le 200$ and are not part of this claim.

## Expansion

The cubic codes are classified through the commutation matrix of their corner operators (the source's Section III). For the distance, Haah shows that every logical operator of finite support on $\mathbb{Z}^3$ is a product of finitely many generators, using an erasing technique that shrinks a finite logical operator one layer at a time from any face (two orthogonal edges on each face are good for erasing); a lemma for translation-invariant codes with interaction range $r$ then converts this into $d(L) \ge L$ on $\mathbb{Z}_L^3$. The lower bound $k \ge 2$ holds because the product of all generators of each type is the identity on a periodic lattice, and the upper bound $k \le 4L$ follows by exhibiting $L^3 - 2L$ independent $Z$-type generators outside a straight tunnel and arguing line by line inside it. For part 2, a segment is first deformed into at most three flat segments along the coordinate axes; for a flat segment that is long compared with its width, constraints from generators that touch its boundary in exactly two sites (the source's confusing constraints) force the Pauli content along edges to satisfy a linear recursion whose solutions are eventually trivial, so the segment is equivalent to a disconnected one.

Key unstated prerequisites needed before this node is ready for formalization:

- Translation-invariant stabilizer codes on $\mathbb{Z}^3$ and $\mathbb{Z}_L^3$, and the commutation conditions on the corner operators of cube generators.
- The erasing technique and the lemma relating finite logical operators on $\mathbb{Z}^3$ to the distance on $\mathbb{Z}_L^3$.
- Counting independent generators and relations on the periodic lattice.
- The definitions of logical string segments, equivalence, connectedness and triviality, and the edge recursions of Section V.

## Depends on

- [Stabilizer codes: correctability criterion and distance](../stabilizer-codes-correctability-criterion-and-distance.md)

## Proof depends on

- [Stabilizer codes: correctability criterion and distance](../stabilizer-codes-correctability-criterion-and-distance.md)

## Sources

- J. Haah, “Local stabilizer codes in three dimensions without string logical operators”, *Physical Review A* 83(4) (2011), 042330, [doi:10.1103/PhysRevA.83.042330](https://doi.org/10.1103/PhysRevA.83.042330) (Section II and Table I (Code 1), equation (8); Section IV, Theorem 1 and Lemma 2; Section V, Definitions 1–4 and Theorem 2; Section VI, Table III (bounds $2 \le k \le 4L$) and Table II (empirical formulae); numbering of the author version [arXiv:1101.1962](https://arxiv.org/abs/1101.1962)).
