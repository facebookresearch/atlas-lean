# Renaming constants preserves the paired ground reductions

Use the input signatures $\Sigma_{\mathrm{mv}}$ and $\Sigma_{\mathrm{id}}$ of the labelled ground-rule construction, which share only the binary symbol $\mathbin{\cdot}$. Let $\Pi_1$ and $\Pi_2$ be its two ground rule sets with left sides over $\Sigma_{\mathrm{mv}}$ and right sides over $\Sigma_{\mathrm{id}}$. For an integer $i$, $u^{(i)}$ replaces each constant in $u$ by its fresh copy with label $i$, leaving positive-arity symbols fixed. For distinct integers $i,j$, write $\Pi^{(i,j)}=\{l^{(i)}\to r^{(j)}:l\to r\in\Pi\}$. Write $\to_R^*$ for zero or more applications of the directed rules in $R$ at subterm occurrences.

For any pairwise distinct integers $i_0,i_1,i_2,i_3$, ground term $s$ over $\Sigma_{\mathrm{mv}}$, and ground terms $a,t$ over $\Sigma_{\mathrm{id}}$, the following equivalence holds:

$$
\bigl(s\to_{\Pi_1}^*t\ \text{and}\ a\mathbin{\cdot}s\to_{\Pi_2}^*t\bigr)
\quad\Longleftrightarrow\quad
\bigl(s^{(i_0)}\to_{\Pi_1^{(i_0,i_1)}}^*t^{(i_1)}\ \text{and}\ a^{(i_3)}\mathbin{\cdot}s^{(i_2)}\to_{\Pi_2^{(i_2,i_3)}}^*t^{(i_3)}\bigr).
$$

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", Advances in Computing Science (ASIAN 98), LNCS 1538, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2, Section 3.1, Lemma 2.
