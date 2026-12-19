# Tight multiparty unique set-disjointness bound

In the $t$-player number-in-hand blackboard model, unique set disjointness $\mathrm{UDISJ}_{n, t}$ has randomized communication complexity $\Omega(n / t)$ for every sufficiently small constant error $\varepsilon > 0$.

## Statement

There is a constant $\varepsilon_0 > 0$ such that the following holds for every constant $\varepsilon \in (0, \varepsilon_0]$ and all $n \ge 1$, $t \ge 2$. In the $t$-player number-in-hand blackboard communication model, each player $j \in \{1, \dots, t\}$ holds a subset $S_j \subseteq \{1, \dots, n\}$ under the promise that either the sets are pairwise disjoint ($S_j \cap S_{j'} = \emptyset$ for all $j \ne j'$) or there is a unique element $a \in \{1, \dots, n\}$ lying in $\bigcap_{j=1}^t S_j$ while all sets are pairwise disjoint outside $\{a\}$. Then

$$
R_{\varepsilon}(\mathrm{UDISJ}_{n, t}) = \Omega(n / t).
$$


## Expansion

Decompose the Gronemeier / Jayram proof into three modules:

1. *Number-in-hand blackboard model and collapsing partition*: define $t$-player conditional information cost under the star-shaped collapsing distribution for $\mathrm{UDISJ}_{n, t}$.
2. *Direct sum for $t$-player $\mathrm{AND}_t$*: reduce $R_{\varepsilon}(\mathrm{UDISJ}_{n, t})$ to $n$ times the $t$-player information cost of $\mathrm{AND}_t$.
3. *Hellinger-distance lower bound for $\mathrm{AND}_t$*: prove $\mathrm{IC}(\mathrm{AND}_t) = \Omega(1/t)$ via multi-party cut-and-paste and Jensen's inequality.

## Depends on

- [Set intersection function](../../randomized-communication-protocols/disj-fn.md)

## Proof depends on

- [Direct sum theorem for conditional information complexity](direct-sum-theorem-for-conditional-information-complexity.md)
- [Conditional information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)

## Background

- [BJKS information-complexity direct-sum lower bound for disjointness](the-bjks-information-complexity-lower-bound-for-disjointness.md)

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, Theorem 1.2, [https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2009.1846](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2009.1846).
- T. S. Jayram, "Hellinger strikes back: a note on the multi-party information complexity of AND", *Proceedings of APPROX–RANDOM 2009*, LNCS 5687, pp. 562–573, 2009, [https://doi.org/10.1007/978-3-642-03685-9_42](https://doi.org/10.1007/978-3-642-03685-9_42).
