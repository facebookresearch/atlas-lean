# The group presentation of an S-machine

Fix an integer $N\ge 1$. Let $Q=\bigcup_{i=1}^N Q_i$ be a finite state alphabet with nonempty, pairwise disjoint parts $Q_i$. Let $Y=\bigcup_{i=1}^{N-1}Y_i$ be a finite tape alphabet disjoint from $Q$, and set $Y_0=Y_N=\varnothing$. Each rule $\theta$ in a finite family of defining rules has letters $\theta_1,\ldots,\theta_N$, distinct across all rule and index pairs and disjoint from $Q\cup Y$. Set $\theta_{N+1}=\theta_1$ for each rule. For every $1\le i\le N$, the rule gives words $U_i=v_{i-1}k_i u_i$ and $V_i=v'_{i-1}k'_i u'_i$, where $k_i,k'_i\in Q_i$, the words $v_{i-1},v'_{i-1}$ use letters from $Y_{i-1}$ and their formal inverses, and $u_i,u'_i$ use letters from $Y_i$ and their formal inverses. Tape words may be empty. Each rule also specifies subsets $Y_j(\theta)\subseteq Y_j$ for $1\le j<N$. The associated group is presented by the state, tape, and rule letters, with relations $U_i\theta_{i+1}=\theta_i V_i$ for every rule and every $1\le i\le N$, and $\theta_{j+1}a=a\theta_{j+1}$ for every rule, every $1\le j<N$, and every $a\in Y_j(\theta)$.

The index $j+1$ in the tape relations matches the first family of relations: letters of $Y_j$ stand between those of $Q_j$ and $Q_{j+1}$, and the rule letter at that place is $\theta_{j+1}$. With this convention, if each $w_j$ is a word in the letters of $Y_j(\theta)$ and their inverses, conjugation applies the rule to the whole word:

$$
\theta_1^{-1}\,U_1w_1U_2w_2\cdots w_{N-1}U_N\,\theta_1=V_1w_1V_2w_2\cdots w_{N-1}V_N.
$$

The source prints the tape relations with $\theta_j$ in place of $\theta_{j+1}$.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Groups with small Dehn functions and bipartite chord diagrams", Geometric and Functional Analysis 16 (2006), no. 6, 1324–1376, doi:10.1007/s00039-006-0580-9; arXiv:math/0411174v3, Section 3.1, p. 9.
