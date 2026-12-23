# Commutators in the filtration of a complete flag stabilizer

Let $F=(V_j)_{j=0}^n$ be a complete flag in an $n$-dimensional vector space $V$ over a field $k$: the subspaces form an increasing chain from $V_0=0$ to $V_n=V$ with $\dim_k V_j=j$. Write $B(F)$ for the group of $k$-linear automorphisms of $V$ preserving every $V_j$.

For each integer $0\le i\le n$, let $B_i$ be the subgroup of all $g\in B(F)$ that induce the identity on $V_j/V_{j-i}$ for every $j$ with $i\le j\le n$. For $0\le i < n$ and $x,y\in B_i$, their commutator lies in the next subgroup:

$$
[x,y]=xyx^{-1}y^{-1}\in B_{i+1}.
$$

When $n=0$ there is no such commutator condition.

## Depends on

- [Automorphisms preserving a complete flag and acting on its quotients](complete-flag-and-its-automorphisms.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Commutator subgroup of a group](../../../commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Extending a linearly independent set within a larger set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md) — for the one-dimensional successive quotients in the case $i=0$.

## Sources

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01 (2025), Chapter 6, p. 91, commutator convention before Example 6.8 and the final display and sentence of Example 6.8. In the display defining $B_i$, we read the quantifier as ranging over $j$ with $i\le j\le n$, keeping $i$ fixed.
