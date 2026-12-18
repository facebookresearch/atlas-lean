# Schofield's generic instability of majority rule

For every non-collegial voting rule there is a policy dimension beyond which, for generic smooth preference profiles, the core is empty and voting cycles are open and dense, while below the Nakamura bound the core is never empty.

**Setting.** A voting rule is a simple game $\mathcal{D}$ on a finite set $N$ of $n$ voters: a nonempty monotone family of decisive coalitions that is proper ($C,C'\in\mathcal{D}$ implies $C\cap C'\neq\emptyset$). It is collegial if $\bigcap\mathcal{D}\neq\emptyset$; otherwise its Nakamura number $v(\mathcal{D})$ is the least number of decisive coalitions with empty intersection. Policies lie in an open set $W\subseteq\mathbb{R}^w$; voter $i$ has a smooth utility $u_i\in C^\infty(W)$, and profiles carry the Whitney $C^1$ topology. Policy $y$ defeats $x$ if all members of some $C\in\mathcal{D}$ strictly prefer $y$; the core is the set of undefeated points, and the cycle set is the set of points through which there are local defeat cycles.

**Theorem (Schofield 1983).** For strict simple majority with $n\ge3$, let $w(n)=2$ for odd $n$ and $w(n)=3$ for even $n$. For generic smooth profiles on a smooth policy space of dimension at least $w(n)$ the core is empty. If the dimension is strictly greater than $w(n)$, majority preference cycles are dense for generic profiles.

By contrast, if $W$ is compact and convex, preferences are continuous and convex, and $w\le v(\mathcal{D})-2$, the core is nonempty (Nakamura).

**Conventions.** For majority rule with an odd number $n\ge 3$ of voters, $v(\mathcal{D})=3$, so cores exist in one dimension (the median voter) and fail generically in higher dimension.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Characterize local core points by a first-order condition: no direction lies in the positive cone of gradients of all members of a decisive coalition.
- Show by transversality that, for generic profiles in high enough dimension, this condition fails at every point.
- Construct local cycles near each point from the failure of the gradient condition, giving openness and density of the cycle set.

## Sources

- Schofield, N. (1983). Generic instability of majority rule. Review of Economic Studies 50, 695-705 (original source).
- Related record by the same author: [The Geometry of Voting (CaltechAUTHORS, 1983)](https://doi.org/10.7907/1qdcd-h9911).
