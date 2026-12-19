# Finite verbal width makes a verbal subgroup definable by equations

**Lemma (Garreta, Miasnikov and Ovchinnikov, §2.3, equation (1)).** Let $G$ be a group and $w$ a word in $m$ variables. Write $w(G)=\{w(g_1,\ldots,g_m):g_1,\ldots,g_m\in G\}$ for the set of its values. Suppose every element of the verbal subgroup $\langle w(G)\rangle$ is a product of at most $n$ values of $w$ or their inverses, for a fixed positive integer $n$. Then $\langle w(G)\rangle$ is definable by equations in $G$: an element $x\in G$ belongs to it exactly when the following equation has a solution with $\mathbf y_i,\mathbf z_i\in G^m$ for $1\le i\le n$:

$$
x=\prod_{i=1}^{n} w(\mathbf y_i)w(\mathbf z_i)^{-1}.
$$

Every factor on the right belongs to the verbal subgroup. Conversely, place each factor of a product of at most $n$ signed word values in a separate pair, using the all-identity tuple for the unused slot. Use all-identity tuples in any remaining pairs.

## Depends on

- [Group](../../group-basics/group.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Sources

- A. Garreta, A. Miasnikov and D. Ovchinnikov, “Diophantine problems in solvable groups,” *Bulletin of Mathematical Sciences* 10(1), 2020, article 2050005, doi:10.1142/S1664360720500058; <https://arxiv.org/abs/1805.04085v2>, §2.3, p. 11, equation (1).
