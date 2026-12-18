# Positive satisfiability in an extended Cayley graph

Fix a finite generating set of a group $H$. On the domain $H$, use two binary relation symbols for each $g\in H$: $R_g(u,v)$ holds if $ug=v$, and $R_g^*(u,v)$ holds if $ug^k=v$ for some integer $k\ge 0$. The problem $\mathrm{SAT}^+(H)$ asks whether a closed sentence $\exists y_1\cdots\exists y_m\,\varphi$ is true in this structure. Here $\varphi$ is built by conjunction and disjunction from atoms $R_g(y_i,y_j)$, $R_g^*(y_i,y_j)$, and equalities of variables, with $1\le i,j\le m$ and no negation. Each relation label $g$ in the input is given as a word in the fixed generators and their inverses.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- P. Bergsträßer, M. Ganardi and G. Zetzsche, "A characterization of wreath products where knapsack is decidable", STACS 2021, LIPIcs 187 (2021), article 11, doi:10.4230/LIPIcs.STACS.2021.11; arXiv:2101.06132v1, Section 3, logical formulation preceding Theorem 3.2.
