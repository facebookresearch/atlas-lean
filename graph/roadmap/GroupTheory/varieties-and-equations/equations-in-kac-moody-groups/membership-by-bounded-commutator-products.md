# Defining a subgroup by bounded products of ambient commutators

Let $E$ be a subgroup of a group $G$. Suppose $[G,G]\subseteq E$, $E=[E,E]$, and there is a fixed positive integer $w$ such that every element of $[E,E]$ is a product of at most $w$ commutators of elements of $E$. Use $[a,b]=aba^{-1}b^{-1}$.

For $x\in G$, membership $x\in E$ is equivalent to solvability of the single equation

$$
x^{-1}\prod_{j=1}^{w}[u_j,v_j]=1
$$

in the $2w$ unknowns $u_j,v_j$ ranging over $G$, not just over $E$. The width bound is on commutators inside $E$; the inclusion of the ambient commutator subgroup is a separate hypothesis.

## Depends on

- [Group](../../group-basics/group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md)
- [Commutator width of the derived subgroup](../../commutators-and-engel-conditions/commutator-width/commutator-width.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Expansion

Check the source for the ambient commutator inclusion as well as for perfectness and a positive width bound in the affine case. A convention assigning width zero when no bound exists does not give the required bound.

## Sources

- J. Morita and E. Plotkin, *Elementary equivalence of Kac-Moody groups*, arXiv:2103.04575v3 (2023). The conditional statement is derived in the contributing change.
