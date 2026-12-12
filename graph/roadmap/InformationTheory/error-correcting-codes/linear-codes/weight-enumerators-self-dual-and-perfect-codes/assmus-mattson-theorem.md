# Assmus–Mattson theorem

If a binary linear code and its dual have few distinct weights relative to the minimum distance, then the supports of the codewords of each fixed weight form combinatorial t-designs.

**Theorem (Assmus–Mattson, 1969).** Let $C$ be a binary linear $[n, k, d]$ code with $1 \le k \le n - 1$, and let $C^{\perp}$ be its dual, of minimum distance $d^{\perp}$. Let $t$ be an integer with $0 < t < d$, and let $s$ be the number of distinct nonzero weights of codewords of $C^{\perp}$ that lie in $\{1, \ldots, n - t\}$. If $s \le d - t$, then:

1. for every $w$ with $d \le w \le n$ such that $C$ has codewords of weight $w$, the supports of the codewords of weight $w$ in $C$ form a $t$-$(n, w, \lambda_w)$ design for some $\lambda_w \ge 1$;
2. for every $w$ with $\max(d^{\perp}, t) \le w \le n - t$ such that $C^{\perp}$ has codewords of weight $w$, the supports of the codewords of weight $w$ in $C^{\perp}$ form a $t$-$(n, w, \mu_w)$ design for some $\mu_w \ge 1$ (for any dual weight $w < t$, no $w$-subset contains a $t$-set, so the incidence count is vacuously $\mu_w = 0$).

Over $\mathbb{F}_2$ distinct codewords have distinct supports, so these designs have no repeated blocks.

## Expansion

Fix a $t$-subset $T$ of coordinates and consider the code of $C^{\perp}$ shortened on $T$ and the code of $C$ punctured on $T$, which are dual to each other. The punctured code of $C$ has minimum distance at least $d - t$, so the MacWilliams identities determine the weight distribution of the shortened code of $C^{\perp}$ from at most $d - t$ unknowns; since at most $s \le d - t$ nonzero weights below $n - t + 1$ occur, the corresponding Vandermonde-type system is invertible and these weight counts do not depend on $T$. Inclusion–exclusion over subsets of $T$ then shows that the number of codewords of each weight $w$ in the ranges stated whose support contains (or avoids) $T$ is independent of $T$, which is the design property.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear codes, dual codes, shortening and puncturing, and their duality.
- The MacWilliams identities and invertibility of the resulting linear system.
- $t$-designs and inclusion–exclusion over the coordinates of a fixed $t$-set.

## Depends on

- [Linear code](../linear-code.md)
- [Dual code](../dual.md)

## Proof depends on

- [Linear code](../linear-code.md)
- [Dual code](../dual.md)
- [MacWilliams identity](../../macwilliams-identity.md)
- [Weight Enumerator](../../weight-enumerator.md)

## Sources

- E. F. Assmus, Jr. and H. F. Mattson, Jr., "New 5-designs", *Journal of Combinatorial Theory* 6(2) (1969), 122–151, [doi:10.1016/S0021-9800(69)80115-8](https://doi.org/10.1016/S0021-9800%2869%2980115-8) (the design theorem for codes with few dual weights, in the binary case with the weight ranges stated above).
