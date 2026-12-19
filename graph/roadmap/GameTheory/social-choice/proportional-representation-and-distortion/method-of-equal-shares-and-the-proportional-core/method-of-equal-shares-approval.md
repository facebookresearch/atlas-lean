# Method of Equal Shares for approval committees

An [approval election](../../computational-social-choice/approval-based-committee-elections.md) consists of a finite set $N$ of $n$ voters, a set $C$ of candidates, approval ballots $A_i \subseteq C$ for $i \in N$ (finite sets), and a committee size $k$, a natural number (the source takes $1 \le k \le \lvert C \rvert$). Each voter starts with a budget $b_i = k/n$ (read as $0$ when $n = 0$) and each candidate costs $1$. Write $N_c = \{i \in N : c \in A_i\}$. A candidate $c$ is [affordable](is-mesaffordable.md) if $\sum_{i \in N_c} b_i \ge 1$, and then its [price](is-mesprice.md) $\rho_c$ is the least $\rho \ge 0$ with $\sum_{i \in N_c} \min(b_i, \rho) = 1$. Starting with $W = \emptyset$, [repeat](is-mesrun.md): if no candidate outside $W$ is affordable stop, otherwise [add](is-messtep.md) an affordable candidate $c \notin W$ whose price is at most the price of every other affordable candidate outside $W$ (ties may be broken either way) and set $b_i := b_i - \min(b_i, \rho_c)$ for $i \in N_c$. A set $W$ is an *output* of the rule if some such run stops at $W$.

## Remarks

[Outputs exist](exists-is-mesoutput-and-priceable.md) when $C$ is finite, $N$ is nonempty and $1 \le k \le \lvert C \rvert$, and every output satisfies $\lvert W \rvert \le k$, may have fewer than $k$ members ($W = \emptyset$ when every ballot is empty) and is [priceable](priceable-committee.md), as Peters and Skowron show.

## Sources

- D. Peters, P. Skowron, "Proportionality and the Limits of Welfarism", EC 2020, arXiv:1911.11747.
- D. Peters, G. Pierczyński, P. Skowron, "Proportional Participatory Budgeting with Additive Utilities", NeurIPS 2021, arXiv:2008.13276.
