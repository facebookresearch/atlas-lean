# Banks' sophisticated agenda outcomes

Under sophisticated voting on amendment agendas, the alternatives that some agenda can make the final winner are exactly the elements of the Banks set of the majority tournament.

**Setting.** Let $A$ be a finite set of $m\ge 1$ alternatives and $T$ the majority tournament of a committee, assumed complete and asymmetric (for example an odd number of voters with strict preferences): $a\,T\,b$ means a strict majority prefers $a$ to $b$. An amendment agenda is a linear ordering $\alpha=(a_1,\dots,a_m)$ of $A$: first $a_1$ is paired with $a_2$, the majority winner is paired with $a_3$, and so on, the last winner being adopted. Sophisticated voting means every vote is cast by backward induction on the binary voting tree, so each node's outcome is the majority-preferred one of the sophisticated outcomes of its two successors; the resulting final outcome $s_T(\alpha)$ depends only on $T$ and $\alpha$.

**Theorem (Banks 1985).** For every tournament $T$ arising this way,

$$
\{s_T(\alpha):\alpha \text{ an amendment agenda on } A\}=\mathrm{BA}(T),
$$

the Banks set of $T$.

**Conventions.** When $m=1$ both sides equal $A$. If $T$ has a Condorcet winner, every agenda yields it, consistent with the Banks set being that singleton. Since the Banks set lies in the uncovered set, a chair controlling the agenda can achieve only uncovered alternatives.

## Depends on

- [Banks set of a tournament](banks-set-of-tournament.md)

## Proof depends on

- [Banks set of a tournament](banks-set-of-tournament.md)

## Expansion

- Show by backward induction that the sophisticated outcome of an agenda is obtained from a chain built from the end of the agenda, each new alternative entering only if it beats every alternative already in the chain.
- Deduce that the chain is a transitive subset with the outcome as top and that no alternative outside can beat all of it, so the outcome lies in the Banks set.
- Conversely, given a maximal transitive subset, place its elements last in the agenda in decreasing order, the top before the lower members, and all other alternatives first, and verify that its top is the sophisticated outcome.

## Sources

- Banks, J. S. (1985). [Sophisticated voting outcomes and agenda control](https://doi.org/10.1007/bf00649265). Social Choice and Welfare.
