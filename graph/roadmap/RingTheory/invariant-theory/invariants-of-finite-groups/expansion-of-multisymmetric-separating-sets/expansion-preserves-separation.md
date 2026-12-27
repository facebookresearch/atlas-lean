# Expanding multisymmetric invariants preserves separation

Let $K$ be any field, let $n\ge 1$, and set $V=K^n$. On $V^m$ the symmetric group $S_n$ acts by applying the **same** permutation of the $n$ coordinates to each of the $m$ vectors. Write $x_i^{(j)}$ for coordinate $i$ of vector $j$. The polynomials in these $nm$ variables fixed by this action are called multisymmetric; they make up $K[V^m]^{S_n}$.

Call a subset of this invariant ring *separating* if every pair of points of $V^m$ distinguished by an invariant is distinguished by an element of the subset. For this finite group, this means distinguishing any two $K$-points in distinct orbits.

Suppose $m_0\ge\lfloor n/2\rfloor+1$ and $S\subseteq K[V^{m_0}]^{S_n}$ is separating. For an integer $m\ge m_0$, call a tuple $J=(j_1,\ldots,j_{m_0})$ admissible if $1\le j_1<\cdots<j_{m_0}\le m$. For $f\in S$, form $f^{(J)}$ by the substitution

$$
x_i^{(t)}\longmapsto x_i^{(j_t)}\qquad (1\le i\le n,\ 1\le t\le m_0).
$$

The expanded set consists of all $f^{(J)}$ obtained in this way, with the original blocks in their original order. For every $m\ge m_0$, this set $S^{[m]}$ is separating for $K[V^m]^{S_n}$.

## Depends on

- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) and [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md), for simultaneous coordinate permutation on the copies of $V$ and for the pairs of $K$-points to be distinguished.
- [The fixed subring of a group action](../fixed-subring.md), applied to the coordinate ring in the variables $x_i^{(j)}$, gives the multisymmetric invariant ring in Lopatin–Reimers (v2, p. 1).
- Lopatin–Reimers, v2, p. 2, give the separation condition, its finite-group orbit formulation, and the admissible substitutions defining the expansion in (1.3).

## Proof depends on

- Lopatin–Reimers, Remark 1.1 (v2, p. 3), lets the proof test expansion on a chosen separating set rather than fixing a special form for the given $S$.
- Lemma 3.2 (v2, p. 5) restricts to $n-1$ coordinates by deleting a common last coordinate in the compared vectors, giving the separation needed for induction on $n$.
- Lemma 3.3 and Remark 3.4 (v2, p. 5) allow the first $m-1$ vectors to be aligned by a common permutation after the induction in §4 (p. 7) identifies $(S^{[m-1]})^{[m]}$ with $S^{[m]}$ for $m>m_0$.
- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md) and [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) enter (2.1)–(2.2) and Lemma 2.2 (v2, pp. 3–4), where successive refinements of the coordinate-equality partitions give a singleton block when the intersections of the successive coordinate stabilizers strictly shrink at least $\lfloor n/2\rfloor$ times.
- Lemmas 3.5–3.7 (v2, pp. 5–6) give orbit equality in the two cases used in §4: a redundant stabilizer condition or a singleton block in the common refinement.

## Expansion

Formalize the admissible block substitutions of (1.3) and the separation implication of Theorem 1 for all $m\ge m_0$.

## Sources

- Artem Lopatin and Fabian Reimers, [*Separating invariants for multisymmetric polynomials*](https://doi.org/10.1090/proc/15292), *Proceedings of the American Mathematical Society* **149** (2021), no. 2, 497–508. Locators for [arXiv:1911.04850v2](https://arxiv.org/abs/1911.04850v2): action and coordinate functions, p. 1; separation, admissible tuples and (1.3), p. 2; Theorem 1 and Remark 1.1, p. 3; proof of Theorem 1, §4, p. 7.
