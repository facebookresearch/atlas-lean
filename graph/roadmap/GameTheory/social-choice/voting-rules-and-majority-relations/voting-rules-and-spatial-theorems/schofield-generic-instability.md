# Schofield's generic instability of majority rule

For every non-collegial voting rule there is a policy dimension beyond which, for generic smooth preference profiles, the core is empty and the points on voting cycles form an open dense set, while below the Nakamura bound continuous convex preferences on a nonempty compact convex policy space always have a nonempty core.

**Setting.** A voting rule is a simple game $\mathcal{D}$ on a finite set $N$ of $n$ voters: a nonempty monotone family of decisive coalitions that is proper ($C,C'\in\mathcal{D}$ implies $C\cap C'\neq\emptyset$). It is collegial if $\bigcap\mathcal{D}\neq\emptyset$; otherwise its Nakamura number $v(\mathcal{D})$ is the least number of decisive coalitions with empty intersection. Policies lie in an open set $W\subseteq\mathbb{R}^w$; voter $i$ has a smooth utility $u_i\in C^\infty(W)$, and profiles carry the Whitney $C^1$ topology. A statement holds for *generic* profiles if it holds on a countable intersection of open dense sets of profiles. Policy $y$ defeats $x$ if all members of some $C\in\mathcal{D}$ strictly prefer $y$; the core is the set of undefeated points, and the cycle set is the set of points through which there are local defeat cycles, that is, defeat cycles contained in arbitrarily small neighbourhoods of the point.

**Theorem (Schofield 1983).** For strict simple majority with $n\ge3$, let $w(n)=2$ for odd $n$ and $w(n)=3$ for even $n$. For generic smooth profiles on a smooth policy space of dimension at least $w(n)$ the core is empty. If the dimension is strictly greater than $w(n)$, majority preference cycles are dense for generic profiles: on the open policy set $W$ the cycle set is dense, and it contains an open dense set.

**Non-collegial games in general.** For every non-collegial $\mathcal{D}$ and $w\ge n$, the points of $W$ on defeat cycles form an open dense set for generic smooth profiles, and the cycle set contains an open dense set.

By contrast, if $W$ is nonempty, compact and convex, preferences are continuous and convex, and $w\le v(\mathcal{D})-2$, the core is nonempty (Nakamura).

**Conventions.** For majority rule with an odd number $n\ge 3$ of voters, $v(\mathcal{D})=3$, so cores exist on a compact interval with continuous convex preferences (the median voter) and fail generically in higher dimension. Compactness is needed: on $(0,1)$ increasing utilities leave the core empty.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Derive a necessary first-order condition for local core points: no direction has a positive inner product with the gradients of all members of a decisive coalition. The condition is not sufficient: for $u_i(x)=\lVert x\rVert^2$ for all $i$ it holds at $0$, but every nonzero policy near $0$ defeats $0$.
- Show by transversality that, for generic profiles in high enough dimension, this condition fails at every point.
- For local cycles at a point $x$ it is enough to find directions $v_1,\dots,v_r$, each with a positive inner product with the gradients of all members of some decisive coalition, and numbers $c_j>0$ with $\sum_jc_jv_j=0$. Small successive steps $\varepsilon c_jv_j$ then close up, and by continuity of the gradients each step is a strict improvement for its coalition, also when the cycle starts at a point near $x$. A defeat cycle survives small moves of its points, so the points on defeat cycles form an open set.
- For generic profiles the gradients at the points of an open dense set are in general position, any at most $w$ of them being linearly independent: a small local perturbation achieves this at one point of a given ball, the condition is open, and a countable base of balls suffices.
- Let $x$ be such a point, let the rule be strict simple majority and $w>w(n)$, and let $V$ be the open set of directions that have a positive inner product with the gradients of a majority. It is enough to show that $V$ meets every hyperplane $H$ through $0$: then $V$ lies in no closed half-space, and some positive combination of finitely many of its elements is $0$. Project the gradients to $H$. By general position at most one projection is zero. If $n$ is odd and none is zero, one of two opposite generic directions in $H$ lies in $V$. If $n$ is odd and one is zero, no two of the other $n-1$ projections are parallel; cross the hyperplane in $H$ orthogonal to one of them alone, so that the number of positive products changes by one and is not half of $n-1$ on one of the two sides, and take this direction or its opposite. If $n$ is even and none is zero, at most one pair of projections is parallel, since two such pairs would make three or four gradients dependent; cross the hyperplane of a projection outside this pair in the same way. If $n$ is even and one is zero, choose a direction in $H$ orthogonal to two of the other projections and to no third one, which is possible because $w\ge4$. This direction or its opposite has positive products with at least $(n-2)/2$ of the remaining $n-3$, and a small change of it gains the two omitted ones, which makes $n/2+1$.
- For a general non-collegial game and $w\ge n$, let the $n$ gradients at $x$ be linearly independent. Choose $v_1,\dots,v_n$ with $\nabla u_i(x)\cdot v_j=1$ for $i\ne j$ and $\nabla u_j(x)\cdot v_j=-(n-1)$, all by the same linear right inverse, so that $\sum_jv_j=0$. No voter belongs to all decisive coalitions, so by monotonicity every $N\setminus\{j\}$ is decisive, and each $v_j$ improves for a decisive coalition.
- The failure of the first-order condition for core points does not give cycles by itself. Identical utilities have no local cycles, but small perturbations of them can: for $u_i(x)=x_1+x_2+x_3+\varepsilon x_i$, $i=1,2,3$, on a ball in $\mathbb{R}^3$, small successive steps proportional to $(1,1,-2)$, $(1,-2,1)$ and $(-2,1,1)$ close up, and each improves two of the three voters.

## Sources

- Schofield, N. (1983). Generic instability of majority rule. Review of Economic Studies 50, 695-705 (original source).
- Related record by the same author: [The Geometry of Voting (CaltechAUTHORS, 1983)](https://doi.org/10.7907/1qdcd-h9911).
