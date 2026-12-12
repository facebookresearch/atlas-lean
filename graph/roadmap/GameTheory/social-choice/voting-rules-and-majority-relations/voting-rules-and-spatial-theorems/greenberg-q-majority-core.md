# Greenberg's q-majority core existence

With continuous quasi-concave utilities on a compact convex policy set in d dimensions, a supermajority rule requiring a fraction q larger than d/(d+1) always has an undefeated policy, and this threshold cannot be lowered.

**Setting.** Let $W\subseteq\mathbb{R}^d$, $d\ge 1$, be nonempty, compact and convex, and let $n\ge 1$ voters have continuous quasi-concave utilities $u_i:W\to\mathbb{R}$. For $q\in(0,1]$, policy $y$ $q$-defeats $x$ if

$$
\#\{i: u_i(y)>u_i(x)\}\ \ge\ qn .
$$

The $q$-core is the set of $x\in W$ that no $y\in W$ $q$-defeats.

**Theorem (Greenberg 1979).**

- If $q>\tfrac{d}{d+1}$, the $q$-core is nonempty for every $n$ and every such profile.
- If $q\le\tfrac{d}{d+1}$, there is a profile with empty $q$-core: take $n=d+1$ voters with Euclidean preferences whose ideal points are the vertices of a $d$-simplex $W$.

**Remarks.** Under the first condition any $d+1$ coalitions of size at least $qn$ share a member, which is what the existence proof uses. In the example, every coalition of $d$ voters is decisive, a point outside the convex hull of a coalition's ideal points is defeated by its projection onto that hull, and the facets of a simplex have empty common intersection.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Show that any $d+1$ coalitions of size at least $qn$ intersect when $q>d/(d+1)$, by counting complements.
- Write $F(y)$ for the closed set of points not $q$-defeated by $y$. If a point $x$ in the convex hull of a finite set of proposals lies outside every associated $F(y)$, express it as a convex combination of at most $d+1$ proposals by Carathéodory. Their decisive coalitions have a common voter, who strictly prefers every proposal in the combination to $x$, contrary to quasi-concavity.
- Thus the sets $F(y)$ satisfy the KKM covering condition. Compactness and the KKM lemma give a point in their common intersection.
- Verify the simplex example via projections onto convex hulls of $d$-element coalitions.

## Sources

- Greenberg, J. (1979). [Consistent Majority Rules over Compact Sets of Alternatives](https://doi.org/10.2307/1910410). Econometrica 47, 627.
