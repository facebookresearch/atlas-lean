# Equal shares for participatory budgeting satisfies EJR up to one project

In participatory budgeting with $n$ voters, budget $L$ and nonnegative additive utilities $u_i(W) = \sum_{p \in W} u_i(p)$, a nonempty group $S$ of voters is $(\alpha, T)$-cohesive, for a set $T$ of projects and $\alpha : P \to [0, 1]$, when $\lvert S\rvert / n \ge \mathrm{cost}(T)/L$ and $u_i(p) \ge \alpha(p)$ for all $i \in S$ and $p \in T$. An outcome $W$ satisfies EJR when every $(\alpha, T)$-cohesive group $S$ has a member $i$ with $u_i(W) \ge \sum_{p \in T} \alpha(p)$, and EJR up to one project when every such group has a member $i$ with $u_i(W) \ge \sum_{p \in T} \alpha(p)$ or $u_i(W \cup \{p^*\}) > \sum_{p \in T} \alpha(p)$ for some project $p^* \in P$, not necessarily in $T$. The Method of Equal Shares gives each voter budget $L/n$ and repeatedly funds a project $p$ that is $\rho$-affordable for the least $\rho$, meaning $\sum_i \min(b_i, \rho \cdot u_i(p)) = \mathrm{cost}(p)$ for the current remaining budgets $b_i$, charging each voter $\min(b_i, \rho \cdot u_i(p))$; it stops when no project is affordable. It runs in strongly polynomial time and its outcome satisfies EJR up to one project. For approval utilities ($u_i(p) = 1$ if $p \in A_i$ and $u_i(p) = 0$ otherwise) with arbitrary costs it satisfies EJR exactly. For general additive utilities an EJR outcome always exists, but unless $\mathrm{P} = \mathrm{NP}$ no rule computable in strongly polynomial time satisfies EJR.

## Proof sketch

The budget argument for committees carries over: if an $(\alpha, T)$-cohesive group were under-represented, every payment its members made was at a rate per unit of utility no higher than the rate at which the group could buy $T$, so the group would retain enough money to fund a further project of $T$, contradicting termination unless one more project of $T$ would already satisfy some member. The up-to-one relaxation absorbs the indivisibility of that last project; for approval utilities it never applies, which gives exact EJR. Existence of exact EJR outcomes follows from a greedy rule that repeatedly serves a most cohesive group, and the hardness comes from the single-voter case, in which EJR requires solving a knapsack problem.

## Depends on

- [Participatory budgeting with approval ballots and project costs](participatory-budgeting-approval-costs.md)
- [Method of Equal Shares for approval committees](method-of-equal-shares-approval.md)

## Proof depends on

- [The Method of Equal Shares satisfies extended justified representation and priceability](method-of-equal-shares-ejr-priceability.md)

## Sources

- D. Peters, G. Pierczyński and P. Skowron, "Proportional Participatory Budgeting with Additive Utilities", NeurIPS 2021; arXiv:2008.13276v2 (2022), Section 3, Definition 1 (the rule); Section 3.1, Definitions 4 and 5, Proposition 1, Theorem 2, the paragraph after Definition 5 (approval utilities) and the paragraph after Proposition 1 (strongly polynomial time); Section 4.1, Proposition 3, and Theorem 4 (an EJR outcome exists); arXiv:2008.13276v1 (2020), Section 3.1, Definition 4 (the extra project may be any project). Version v2 requires $p^* \in T$ (Definition 5, Footnote 9), which implies the form stated here.
