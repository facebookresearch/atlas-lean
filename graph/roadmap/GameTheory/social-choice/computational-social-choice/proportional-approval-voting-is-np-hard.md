# Aziz–Gaspers–Gudmundsson–Mackenzie–Mattei–Walsh: PAV winner determination is NP-complete

Deciding whether some committee of a given size reaches a given proportional approval voting score is NP-complete, even when every voter approves exactly two candidates, by a reduction from independent set; committees for approval voting, satisfaction approval voting and reweighted approval voting are found in polynomial time.

**Theorem (Aziz, Gaspers, Gudmundsson, Mackenzie, Mattei and Walsh, 2015).** Let $N = \{1, \dots, n\}$ be voters and $C = \{c_1, \dots, c_m\}$ candidates; voter $i$ casts an approval ballot $A_i \subseteq C$, and a committee size $k \le m$ is given. For a committee $W \subseteq C$ with $|W| = k$, its *PAV score* is $\mathrm{PAV}(W) = \sum_{i \in N} r(|W \cap A_i|)$ with $r(p) = \sum_{j=1}^{p} 1/j$ and $r(0) = 0$, so an empty ballot contributes nothing. The decision problem asks, given $C$, the ballots, $k$ and a rational $s$, whether some committee of size $k$ has PAV score at least $s$. This problem is NP-complete, and it remains NP-complete when every ballot has exactly two candidates. Moreover, unless $\mathrm{FPT} = \mathrm{W}[1]$, a PAV-optimal committee cannot be found in time $f(k) \, m^{O(1)}$ for any function $f$, even with two approvals per ballot.

In contrast, winning committees for approval voting (maximize $\sum_i |W \cap A_i|$), satisfaction approval voting (maximize $\sum_i |W \cap A_i| / |A_i|$ over voters with nonempty ballots) and reweighted approval voting (sequential selection with voter weights $1/(1 + |W \cap A_i|)$) are computed in polynomial time; ties between committees are resolved by a linear order on candidates given with the input.

## Expansion

Membership in NP is witnessed by a committee and its score. For hardness, let $(G, t)$ be an instance of independent set with $G = (V, E)$ and maximum degree $\Delta \ge 2$. For each vertex $v$ create a candidate $c_v$ and $\Delta - \deg(v)$ dummy candidates; create one voter per edge $\{u, v\}$ approving $c_u$ and $c_v$, and for each vertex $v$ create $\Delta - \deg(v)$ voters, each approving $c_v$ and its own dummy candidate; set $k = t$ and $s = \Delta t$. Then every $c_v$ is approved by exactly $\Delta$ voters and every dummy by exactly one, so adding a candidate to a committee raises the score by at most $\Delta$, with equality only for a vertex candidate none of whose neighbours is already chosen. For a set $W$ of $t$ vertex candidates, a voter with exactly one approved member contributes $1$ and an edge voter with both endpoints in $W$ contributes $\tfrac32$, so

$$
\mathrm{PAV}(W) = \Delta t - \tfrac12 \, |E(W)|,
$$

where $E(W)$ is the set of edges of $G$ with both endpoints in $W$: such an edge is counted twice in $\Delta t$ but contributes only $\tfrac32$. A committee containing a dummy candidate scores less than $\Delta t$ because that candidate adds at most $1 < \Delta$. Hence a committee of score at least $\Delta t$ exists if and only if $G$ has an independent set of size $t$. Since the reduction keeps $k = t$, it is also a parameterized reduction from independent set, which is $\mathrm{W}[1]$-hard. The positive results hold because the approval and satisfaction objectives are sums of separate contributions of the candidates, and reweighted approval voting makes $k$ greedy rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Approval ballots, committees of fixed size, the PAV, AV, SAV and RAV objectives with the empty-ballot conventions, and tie-breaking by a given linear order on candidates.
- NP-completeness of independent set, and its $\mathrm{W}[1]$-hardness for parameter $t$.
- The padded reduction and the score identity $\Delta t - \tfrac12 |E(W)|$ for committees of vertex candidates.

## Depends on

- [Thiele methods for approval committee elections](../proportional-representation-and-distortion/extended-and-proportional-justified-representation/thiele-methods.md)

## Proof depends on

- [Thiele methods for approval committee elections](../proportional-representation-and-distortion/extended-and-proportional-justified-representation/thiele-methods.md)
- [INDEPENDENT SET on cubic planar graphs is NP-complete](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/independent-set-on-cubic-planar-graphs/independent-set-cubic-planar-np-complete.md)

## Sources

- Haris Aziz, Serge Gaspers, Joachim Gudmundsson, Simon Mackenzie, Nicholas Mattei and Toby Walsh, "Computational aspects of multi-winner approval voting", Proceedings of the 14th International Conference on Autonomous Agents and Multiagent Systems (AAMAS 2015), IFAAMAS (2015), 107–115, [https://doi.org/10.65109/NHTY2001](https://doi.org/10.65109/NHTY2001) (main results; numbered locators on the next bullet).
- Haris Aziz, Serge Gaspers, Joachim Gudmundsson, Simon Mackenzie, Nicholas Mattei and Toby Walsh, "Computational aspects of multi-winner approval voting", arXiv version, [https://arxiv.org/abs/1407.3247v1](https://arxiv.org/abs/1407.3247v1) (rules and tie-breaking in "Formal Background"; Theorem 1 and its proof and Corollary 1 in "Winner Determination").
