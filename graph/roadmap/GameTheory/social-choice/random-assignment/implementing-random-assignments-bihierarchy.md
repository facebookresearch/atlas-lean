# Budish–Che–Kojima–Milgrom: implementing random assignments under constraints

If the constraint sets form a bihierarchy, every fractional assignment can be written as a lottery over integral assignments that round every constrained sum down or up, a generalization of the Birkhoff–von Neumann theorem; containing no odd cycle is necessary for this.

**Theorem (Budish, Che, Kojima and Milgrom, 2013).** Let $\Omega$ be a finite set, in the assignment setting $\Omega = N \times O$ for finite sets $N$ of agents and $O$ of objects. A *constraint structure* is a family $H$ of subsets of $\Omega$ containing every singleton $\{\omega\}$. For $X = (x_\omega) \in \mathbb R_{\ge 0}^{\Omega}$ and $S \subseteq \Omega$ write $x_S = \sum_{\omega \in S} x_\omega$. $H$ is *universally implementable* if every $X$ with entries in $[0, 1]$ is a convex combination $X = \sum_{k=1}^K \lambda_k X^k$ with $\lambda_k > 0$, $\sum_k \lambda_k = 1$, and every $X^k$ integral with $x^k_S \in \{\lfloor x_S \rfloor, \lceil x_S \rceil\}$ for all $S \in H$. A *hierarchy* is a family of sets any two of which are disjoint or nested, and $H$ is a *bihierarchy* if $H = H_1 \cup H_2$ with $H_1 \cap H_2 = \emptyset$ and $H_1$, $H_2$ hierarchies.

1. Every bihierarchy is universally implementable. Consequently, for integer quotas $\underline q_S \le \overline q_S$, every $X$ with $\underline q_S \le x_S \le \overline q_S$ for all $S \in H$ is a lottery over integral assignments satisfying the same quotas.
2. For a bihierarchy and an $X$ with rational entries, given in binary, such a decomposition is computed in time polynomial in $|H|$ and the encoding of $X$.
3. If $H$ is universally implementable, it contains no *odd cycle*: no sequence of sets $S_1, \dots, S_l \in H$ with $l$ odd and distinct elements $\omega_1, \dots, \omega_l$ such that $\omega_i \in S_i \cap S_{i+1}$ for $i < l$, $\omega_l \in S_l \cap S_1$, and each $S_i$ contains exactly two of the $\omega_j$.

For $|N| = |O|$, the bihierarchy of singletons and rows $\{i\} \times O$ (in $H_1$) together with columns $N \times \{a\}$ (in $H_2$), applied to a bistochastic $X$ (every row and column sum equal to $1$), gives the Birkhoff–von Neumann theorem: $X$ is a convex combination of permutation matrices. The source also gives a partial converse to part 1 for constraint structures in the two-sided assignment setting that contain all rows and columns, under the size assumptions of its Theorem 2.

## Expansion

The proof shows that the incidence matrix of a bihierarchy (rows indexed by constraint sets, columns by elements of $\Omega$) is totally unimodular. By Ghouila-Houri's criterion it suffices to colour every subfamily $E \subseteq H$ red and blue so that each element lies in a number of red sets and a number of blue sets differing by at most one: within $E \cap H_i$, peel off layers of inclusion-maximal sets, which are pairwise disjoint because $H_i$ is a hierarchy, and colour the layers alternately, starting with blue in $H_1$ and with red in $H_2$; an element lies in one set of each of the first few layers of each hierarchy, so its blue and red counts differ by at most one. Then the polytope $\{X' : \lfloor x_S \rfloor \le x'_S \le \lceil x_S \rceil \ \forall S \in H\}$ has integral vertices, and $X$ lies in it, so $X$ is a convex combination of integral points of the polytope; integrality of singleton coordinates makes them $0$ or $1$. The polynomial-time algorithm represents $X$ as a flow in a network whose vertices are the sets of the two hierarchies, and repeatedly shifts flow around a cycle of fractional edges in both directions until a new constraint sum becomes an integer, writing $X$ as a mixture of two assignments with strictly more integral constraint sums. For part 3, the assignment putting $\tfrac12$ on each $\omega_i$ has $x_{S_i} = 1$ for every $i$, and an integral assignment with all these sums equal to $1$ would have to alternate $1, 0, 1, \dots$ around a cycle of odd length.

Key unstated prerequisites needed before this node is ready for formalization:

- Constraint structures, hierarchies, bihierarchies, odd cycles, and universal implementability with rounding of constraint sums.
- Total unimodularity, Ghouila-Houri's two-colouring criterion, and integrality of vertices of polytopes with totally unimodular constraint matrices and integral bounds.
- The flow network of a bihierarchy and the cycle-cancelling decomposition, with rational arithmetic for the running-time bound.

## Depends on

None.

## Proof depends on

- [Totally unimodular systems have integral vertices](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/totally-unimodular-systems-have-integral-vertices.md)

## Sources

- Eric Budish, Yeon-Koo Che, Fuhito Kojima and Paul Milgrom, "Designing random allocation mechanisms: theory and applications", American Economic Review 103(2) (2013), 585–623, [https://doi.org/10.1257/aer.103.2.585](https://doi.org/10.1257/aer.103.2.585) (Theorems 1, 2 and 11 and Lemma 1, with proofs in Online Appendices A–C: Lemmas A.1–A.2 and the proof of Theorem 11 in Appendix A, Lemma B.1 and the decomposition algorithm in Appendix B, Lemma 1 and Theorem 2 in Appendix C).
