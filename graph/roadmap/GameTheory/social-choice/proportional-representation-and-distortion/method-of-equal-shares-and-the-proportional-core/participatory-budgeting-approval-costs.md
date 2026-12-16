# Participatory budgeting with approval ballots and project costs

**Participatory budgeting instance** (Peters, Pierczyński and Skowron, arXiv:2008.13276v2, Section 2). For a set $N$ of voters and a set $P$ of projects, a participatory budgeting instance consists of a real cost $\mathrm{cost}(p) > 0$ for each project $p$, a real budget $L > 0$ and, for each voter $i$, an approval ballot $A_i$, a finite set of projects. A finite set $W$ of projects is a *feasible outcome* when $\mathrm{cost}(W) = \sum_{p \in W} \mathrm{cost}(p) \le L$.

## Remarks

The source's claims beyond the statement above. In v2, Section 2, the voter and project sets are finite, costs, budget and per-project utilities are nonnegative rationals, and each project has positive utility for at least one voter. Write $n=|N|$ and $u_i(W)=\sum_{p\in W}u_i(p)$. Approval utilities assign $1$ on $A_i$ and $0$ elsewhere, so [the utility of a set](../../computational-social-choice/sum-approval-utility.md) counts its approved projects. With cost $1$ per project and budget $k$, the committee-size bound is $|W|\le k$ (Section 2).

The source defines EJR for a rule's feasible outcomes (v2, Section 3.1). For positive $n$ and $L$, a $T$-cohesive group $S$ can afford $T$ from its share of the budget, $|S|/n\ge\mathrm{cost}(T)/L$, and every voter in $S$ approves every project in $T$. Approval EJR asks that some voter $i\in S$ have $|A_i\cap W|\ge|T|$ (Definition 3). For additive utilities, $(\alpha,T)$-cohesiveness keeps the budget test and requires $u_i(p)\ge\alpha(p)$ for every $i\in S$ and $p\in T$, with $\alpha:P\to[0,1]$. EJR then asks that some $i\in S$ have $u_i(W)\ge\sum_{p\in T}\alpha(p)$ (Definition 4). EJR up to one project also permits $u_i(W\cup\{p^*\})>\sum_{p\in T}\alpha(p)$ for some $p^*\in T$ (Definition 5). Version v1 allows $p^*$ to be any project (Section 3.1, Definition 4); v2 explains the distinction in Footnote 9. For approval utilities, v2 notes that EJR and EJR up to one project coincide (paragraph after Definition 5).

In Lean, `PBInstance.IsCohesiveGroup` and `PBInstance.IsAlphaCohesiveGroup` require nonempty groups: otherwise the empty group and empty project set pass the budget and unanimous-approval tests but cannot supply a representative (`PBInstance.emptyGroup_conditions`). The three EJR predicates apply to finite project sets whether or not they are feasible, and `PBInstance.SatisfiesAdditiveEJRUpToOne` uses v1's choice of extra project. The equivalences for approval utilities and the unit-cost specialization are `PBInstance.satisfiesAdditiveEJR_approvalUtility_iff` and `PBInstance.unitCost_committeeElection`.

## Sources

- D. Peters, G. Pierczyński and P. Skowron, "Proportional Participatory Budgeting with Additive Utilities", arXiv:2008.13276v2 (2022), Section 2 and Section 3.1, Definitions 2–5, Footnote 9 and the paragraph after Definition 5; arXiv:2008.13276v1 (2020), Section 3.1, Definition 4.
