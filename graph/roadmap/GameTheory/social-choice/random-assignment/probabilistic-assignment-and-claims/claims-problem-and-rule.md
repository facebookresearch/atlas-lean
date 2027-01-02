# Claims problem and division rule

A claims problem asks how to divide an estate among claimants whose claims together meet or exceed it; a division rule answers every such problem with awards that are nonnegative, bounded by the claims, and exhaust the estate.

**Setting.** Let $N$ be a finite set of claimants, $|N|=n\ge 1$; in variable-population models $N$ ranges over the finite nonempty subsets of an infinite set of potential claimants.

**Definition (claims problem).** A claims problem for $N$ is a pair $(c,E)$ with claims $c\in\mathbb{R}^N_{+}$ and estate $E\ge 0$ such that

$$
\sum_{i\in N}c_i\ge E.
$$

**Definition (division rule).** A division rule $R$ assigns to every claims problem $(c,E)$ an award vector $x=R(c,E)\in\mathbb{R}^N$ with

$$
0\le x_i\le c_i\ \text{ for all } i\in N,\qquad \sum_{i\in N}x_i=E.
$$

The loss of claimant $i$ is $c_i-x_i$.

**Standard notions.** Write $C=\sum_{i\in N}c_i$.

- Proportional rule: $P(c,E)=(E/C)\,c$ if $C>0$; if $C=0$ then $E=0$ and $P(c,0)=0$.
- Equal treatment of equals: $c_i=c_j$ implies $R_i(c,E)=R_j(c,E)$.
- Continuity: $R$ is continuous in $(c,E)$ on the set of claims problems.
- Consistency (variable population): if $x=R(c,E)$ and $\varnothing\ne S\subseteq N$, then $R(c_S,\sum_{i\in S}x_i)=x_S$, where $c_S$ and $x_S$ are restrictions to $S$.
- Duality: the dual of $R$ is $R^d(c,E)=c-R(c,C-E)$, and $R$ is self-dual if $R=R^d$.

**Conventions.** The boundary cases are included; the bounds force $R(c,0)=0$ and $R(c,C)=c$ for every rule.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. O'Neill, A problem of rights arbitration from the Talmud, Mathematical Social Sciences 2 (1982), 345–371: [doi:10.1016/0165-4896(82)90029-4](https://doi.org/10.1016/0165-4896(82)90029-4).
- R. J. Aumann, M. Maschler, Game theoretic analysis of a bankruptcy problem from the Talmud, Journal of Economic Theory 36 (1985), 195–213: [doi:10.1016/0022-0531(85)90102-4](https://doi.org/10.1016/0022-0531(85)90102-4).
