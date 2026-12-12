# Flat counter systems with 1-variable-reducing cycles

A counter system is flat when each control state lies on at most one simple cycle. A cycle is 1-variable-reducing when each of its transitions lowers one fixed counter, by $1$ or by the value of another counter, and leaves every other counter unchanged.

Let $\mathcal C = (X, Q, \Delta)$ be a [counter system with Presburger transitions](counter-systems-with-presburger-transitions.md), with the transition formulas $\mathrm{DEC}_y$ and $\mathrm{SUB}_{y,z}$ defined there.

- A *simple cycle* of $\mathcal C$ is a sequence of $n \ge 1$ transitions $(q_0, \Phi_0, q_1), (q_1, \Phi_1, q_2), \dots, (q_{n-1}, \Phi_{n-1}, q_0)$ in $\Delta$ whose control states $q_0, \dots, q_{n-1}$ are pairwise distinct. Cyclic rotations of the sequence are the same simple cycle, and $n$ is its length.
- A simple cycle is *1-variable-reducing* if there is a counter $y \in X$ such that each $\Phi_i$ is either $\mathrm{DEC}_y$ or $\mathrm{SUB}_{y,z}$ for some counter $z \ne y$, where $z$ may depend on $i$. A counter system $(X, \{q_0, \dots, q_{n-1}\}, \Delta')$ whose transitions $\Delta'$ are exactly those of such a simple cycle is a *1-variable-reducing cycle*.
- $\mathcal C$ is *flat* if every control state lies on at most one simple cycle.

## Depends on

- [Counter systems with Presburger transitions](counter-systems-with-presburger-transitions.md)

## Proof depends on

None.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 2 (flat counter systems, citing Bozga, Iosif and Lakhnech, Leroux and Sutre, and Bardin, Finkel, Leroux and Schnoebelen), Section 5.1 (1-variable-reducing cycles) and Section 5.2 (flat counter systems each of whose simple cycles is 1-variable-reducing).
