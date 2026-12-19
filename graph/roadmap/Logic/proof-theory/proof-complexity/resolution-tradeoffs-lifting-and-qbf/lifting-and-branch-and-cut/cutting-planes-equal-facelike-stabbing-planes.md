# Cutting planes equal facelike stabbing planes

Over finite systems of integer linear inequalities in the unit cube $[0, 1]^n$, cutting planes (CP) and the facelike subsystem of [stabbing planes](../../stabbing-planes-and-semi-algebraic-branching/stabbing-planes-system.md) (SP) simulate each other with two distinct polynomial size bounds: the SP tree-node count is bounded by a polynomial in the CP line count alone, while the CP line count is bounded by a polynomial in the dimension $n$ and the SP tree-node count together.

For any $n \in \mathbb{N}$ and any finite system $F$ of integer linear inequalities $a \cdot x \ge b$ in $n$ variables, let $P_F \subseteq [0, 1]^n$ be the polytope defined by $F$ together with the box inequalities $0 \le x_i \le 1$. A **cutting planes (CP) refutation** of $F$ over $[0, 1]^n$ is a finite sequence $\pi$ of integer linear inequalities ending in $0 \cdot x \ge 1$ where each line is in $F$, is a box axiom $x_i \ge 0$ or $-x_i \ge -1$, is a nonnegative integer linear combination of two earlier lines, or is obtained from an earlier line $a_0 \cdot x \ge b_0$ by dividing $a_0$ by a strictly positive integer $d$ dividing every entry of $a_0$ and rounding the right-hand side up to $\lceil b_0 / d \rceil$; its size is the number of lines $|\pi|$. A **stabbing planes (SP) refutation** of $F$ over $[0, 1]^n$ is a binary tree $T$ rooted at $F$ whose internal nodes branch on integer queries $(a \cdot x \le b - 1,\ a \cdot x \ge b)$ and at each of whose leaves there exists a nonnegative real linear combination of the box inequalities $0 \le x_i \le 1$, the input inequalities in $F$, and the path inequalities yielding $0 \ge 1$ (without storing the multipliers in the tree); its size $|T|$ is the number of tree nodes. A query $(a \cdot x \le b - 1,\ a \cdot x \ge b)$ at a node with polytope $P$ is **facelike** if at least one of $P \cap \{x \in \mathbb{R}^n : a \cdot x \le b - 1\}$ and $P \cap \{x \in \mathbb{R}^n : a \cdot x \ge b\}$ is empty or a face (an exposed subset) of $P$, and an SP refutation is **facelike** if all of its internal queries are facelike.

**Theorem.** There exist polynomials $p_1, p_2 \in \mathbb{N}[X]$ such that for every $n \in \mathbb{N}$ and every finite system $F$ of integer linear inequalities in $n$ variables over $[0, 1]^n$:

1. every CP refutation $\pi$ of $F$ yields a facelike SP refutation $T$ of $F$ with tree-node count $|T| \le p_1(|\pi|)$;
2. every facelike SP refutation $T$ of $F$ yields a CP refutation $\pi$ of $F$ with line count $|\pi| \le p_2(n + |T|)$.

## Remarks

The source's claims beyond the statement above. Fleming, Göös, Impagliazzo, Pitassi, Robere, Tan, and Wigderson state polynomial equivalence of Cutting Planes and Facelike Stabbing Planes for general polytopes presented as finite lists of integer linear inequalities without built-in box axioms in Cutting Planes (CCC 2021, §1, p. 6:2, §1.1, Theorem 1, p. 6:4, and §3.1, Theorem 8, p. 6:10; arXiv:2102.05019v2, §1, p. 1, §1.1, Theorem 1.1, p. 3, and §3.1, p. 9), and measure Stabbing Planes proof size by the total bit-length of an encoding of the proof tree (CCC 2021, §2, p. 6:9; arXiv:2102.05019v2, §2, p. 8) while measuring Cutting Planes size by the number of lines (CCC 2021, §2, p. 6:9; arXiv:2102.05019v2, §2, p. 8). The statement above uses the unit-cube setting $P_F \subseteq [0, 1]^n$ with built-in box inequalities $0 \le x_i \le 1$ in both systems and counts Stabbing Planes tree nodes as in [The stabbing planes proof system](../../stabbing-planes-and-semi-algebraic-branching/stabbing-planes-system.md); under node-count size, the SP-to-CP simulation bound depends on both $n$ and $|T|$ (corresponding to the $O(n)$ CP lines per query in CCC 2021, §2, p. 6:8, and §3.1, Lemmas 11–14, pp. 6:10–6:12; arXiv:2102.05019v2, §2, p. 7, and §3.1, Lemmas 3.3–3.6, pp. 9–11).

## Expansion

Simulating CP by facelike SP is the standard simulation: each Chvátal-Gomory cut $ax \ge \lceil b \rceil$ is a query whose other side is empty. For the converse, walk the facelike SP tree bottom up. At a query, the side that is a face $P \cap \{ax = b'\}$ of $P$ is refuted by the subtree, and Schrijver's lemma lets a CP derivation from $P$ itself simulate a CP refutation of a face of $P$, deriving $ax \ge b' + 1$; combining with the other branch completes the derivation. This mirrors the Dadush-Tiwari quasi-polynomial CP refutations of Tseitin formulas, which were obtained through facelike SP refutations.

## Depends on

- [The stabbing planes proof system](../../stabbing-planes-and-semi-algebraic-branching/stabbing-planes-system.md)

## Proof depends on

None.

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson, "On the power and limitations of branch and cut", *36th Computational Complexity Conference (CCC 2021)*, LIPIcs 200, Article 6, pp. 6:1–6:30, doi:10.4230/LIPIcs.CCC.2021.6: Section 1 (p. 6:2), Section 1.1, Theorem 1 (p. 6:4), Section 2 (pp. 6:8–6:9), and Section 3.1, Theorem 8, Definition 9, and Lemmas 11–14 (pp. 6:10–6:12).
- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson, "On the power and limitations of branch and cut", arXiv:2102.05019v2 (21 May 2021): Section 1 (p. 1), Section 1.1, Theorem 1.1 (p. 3), Section 2 (pp. 7–8), and Section 3.1, Definition 3.1 and Lemmas 3.3–3.6 (pp. 9–11).
