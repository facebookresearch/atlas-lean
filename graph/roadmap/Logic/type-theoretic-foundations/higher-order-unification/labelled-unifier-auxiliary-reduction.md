# A labelled unifier gives a reduction with one auxiliary rule

Take $R_u$, $s=s_{t_{id}}$, and $t$ from the fixed labelled ground-rule family, with $t_{id}$ any ground term over $\Sigma_{id}$. Let $\Sigma_u$ consist of the symbols in $R_u$ and the family symbol $f_u$. Enumerate $R_u$ as $\{l_i\to r_i:1\le i\le m\}$, with $m=|R_u|$, and write $\vec l=(l_1,\ldots,l_m)$ and $\vec r=(r_1,\ldots,r_m)$. Add a fresh binary symbol $\mathrm{cons}$, a fresh constant $\mathrm{nil}$, and a second-order variable $F$ of arity $m+1$. Suppose $\theta$ assigns ground terms over the expanded signature to the eight individual variables, and assigns to $F$ a term with no free variables, so that it unifies

$$F(\vec l,\mathrm{cons}(t,\mathrm{nil}))\overset{?}{=}\mathrm{cons}(s,F(\vec r,\mathrm{nil})).$$

Put $b=\mathrm{cons}(t\theta,\mathrm{nil})$ and $R'=R_u\cup\{b\to\mathrm{nil}\}$. Then $F\theta$ has a body that is a right-nested $\mathrm{cons}$-chain with $k\ge 1$ entries $B_1,\ldots,B_k$ and tail its last formal argument $z_{m+1}$. Each $B_i$ is a term over the expanded signature with variables among the distinct formal arguments $z_1,\ldots,z_{m+1}$. These entries witness a reduction from $s\theta$ to $t\theta$: writing $L_i=B_i[\vec l,b]$ and $U_i=B_i[\vec r,\mathrm{nil}]$ for simultaneous replacement of the formal arguments by the indicated tuples, one has

$$s\theta=L_1,\qquad L_i\to^*_{R'}U_i\quad(1\le i\le k),\qquad U_i=L_{i+1}\quad(1\le i<k),\qquad U_k=t\theta.$$

Each $\to^*_{R'}$ denotes zero or more single-occurrence ground-rule replacements.

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Second-order unification problems](second-order-unification-problems.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", Advances in Computing Science (ASIAN 98), LNCS 1538:4–21 (1998), doi:10.1007/3-540-49366-2_2, Section 4, Lemma 5, converse proof through the reduction following equation (7).
