# Equal shares for participatory budgeting satisfies EJR up to one project

Let $N$ be a nonempty finite voter set, $n = \lvert N\rvert$, and $P$ a finite project set. Take positive rational costs $\mathrm{cost}(p)$ and a positive rational budget $L$, and nonnegative rational per-project utilities $u_i(p)$, extended additively by $u_i(W) = \sum_{p \in W} u_i(p)$ for $W \subseteq P$. For $T \subseteq P$, write $\mathrm{cost}(T) = \sum_{p \in T} \mathrm{cost}(p)$ for its total cost. A nonempty group $S \subseteq N$ is $(\alpha, T)$-cohesive, for $T \subseteq P$ and $\alpha : P \to [0, 1]$, when $\lvert S\rvert / n \ge \mathrm{cost}(T)/L$ and $u_i(p) \ge \alpha(p)$ for all $i \in S$ and $p \in T$. An outcome $W$ satisfies EJR when every $(\alpha, T)$-cohesive group $S$ has a member $i$ with $u_i(W) \ge \sum_{p \in T} \alpha(p)$, and EJR up to one project when every such group has a member $i$ with $u_i(W) \ge \sum_{p \in T} \alpha(p)$ or $u_i(W \cup \{p^*\}) > \sum_{p \in T} \alpha(p)$ for some project $p^* \in P$, not necessarily in $T$. The Method of Equal Shares starts with $W = \varnothing$ and gives each voter the budget $b_i = L/n$. At each step it calls a project $p \in P \setminus W$ $\rho$-affordable, for $\rho \ge 0$, when $\sum_{i \in N} \min(b_i, \rho \cdot u_i(p)) = \mathrm{cost}(p)$ for the current remaining budgets $b_i$; it adds to $W$ a project of $P \setminus W$ that is $\rho$-affordable for the least such $\rho$ and charges each voter $i$ the amount $\min(b_i, \rho \cdot u_i(p))$. It stops when no project of $P \setminus W$ is affordable for any $\rho \ge 0$. It runs in strongly polynomial time and its outcome satisfies EJR up to one project. For approval utilities ($u_i(p) = 1$ if $p$ is in the approval set $A_i$ of voter $i$ and $u_i(p) = 0$ otherwise) with arbitrary costs it satisfies EJR exactly. For general additive utilities an EJR outcome always exists, but unless $\mathrm{P} = \mathrm{NP}$ no rule computable in strongly polynomial time satisfies EJR.

## Proof sketch

The budget argument for committees carries over: if an $(\alpha, T)$-cohesive group were under-represented, every payment its members made was at a rate per unit of utility no higher than the rate at which the group could buy $T$, so the group would retain enough money to fund a further project of $T$, contradicting termination unless one more project of $T$ would already satisfy some member. The up-to-one relaxation absorbs the indivisibility of that last project; for approval utilities it never applies, which gives exact EJR. Existence of exact EJR outcomes follows from a greedy rule that repeatedly serves a most cohesive group, and the hardness comes from the single-voter case, in which EJR requires solving a knapsack problem.

## Depends on

- [Participatory budgeting with approval ballots and project costs](participatory-budgeting-approval-costs.md)
- [Method of Equal Shares for approval committees](method-of-equal-shares-approval.md)

## Proof depends on

- [The Method of Equal Shares satisfies extended justified representation and priceability](method-of-equal-shares-ejr-priceability.md)

## Sources

- D. Peters, G. Pierczyński and P. Skowron, "Proportional Participatory Budgeting with Additive Utilities", NeurIPS 2021; arXiv:2008.13276v2 (2022), Section 2 (the finite election model), Section 3, Definition 1 (the rule); Section 3.1, Definitions 4 and 5, Proposition 1, Theorem 2, the paragraph after Definition 5 (approval utilities) and the paragraph after Proposition 1 (strongly polynomial time); Section 4.1, Proposition 3, and Theorem 4 (an EJR outcome exists); arXiv:2008.13276v1 (2020), Section 3.1, Definition 4 (the extra project may be any project). Version v2 requires $p^* \in T$ (Definition 5, Footnote 9), which implies the form stated here.
