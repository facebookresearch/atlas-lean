# Alon's necklace splitting theorem

A necklace with $k$ kinds of beads, each kind occurring a multiple of $q$ times, can be cut in at most $(q-1)k$ places so that the pieces can be shared among $q$ thieves equally in every kind; a continuous version holds for measures.

**Setting.** Let $k\ge 1$ and $q\ge 2$ be integers and $\mu_1,\dots,\mu_k$ probability measures on $[0,1]$, each absolutely continuous with respect to Lebesgue measure. A $q$-splitting with $r$ cuts consists of points $0<t_1<\dots<t_r<1$, cutting $[0,1]$ into $r+1$ intervals, and a partition of these intervals into families $F_1,\dots,F_q$; let $U_s$ be the union of the intervals in $F_s$.

**Theorem (Alon 1987).**

1. There is a $q$-splitting with at most $(q-1)k$ cuts such that $\mu_t(U_s)=1/q$ for all $t\in\{1,\dots,k\}$ and $s\in\{1,\dots,q\}$.
2. (Discrete form.) If an open necklace has beads of $k$ types, type $t$ occurring $q\,a_t$ times with integers $a_t\ge 1$, it can be cut between consecutive beads in at most $(q-1)k$ places so that the segments can be distributed among $q$ thieves, each receiving exactly $a_t$ beads of each type $t$.

**Conventions.** The bound is optimal: when the beads of each type are consecutive, each block needs $q-1$ interior cuts. The case $q=2$ is due to Goldberg and West, and Alon and West.

## Expansion

- For prime $q$, encode cut positions and assignments in a configuration space with a free $\mathbb{Z}_q$-action and apply the $\mathbb{Z}_q$ Borsuk-Ulam theorem of Barany, Shlosman and Szucs.
- If the result holds for $q_1$ and $q_2$, split first among $q_1$ groups and then each share among $q_2$, using $(q_1-1)k+q_1(q_2-1)k=(q_1q_2-1)k$ cuts.
- Derive the discrete form by replacing each bead with a uniform measure on a unit interval and moving cuts to bead boundaries by an integrality (flow) argument without adding cuts.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Alon, Splitting necklaces, Advances in Mathematics 63 (1987), 247–253: [doi:10.1016/0001-8708(87)90055-7](https://doi.org/10.1016/0001-8708(87)90055-7).
