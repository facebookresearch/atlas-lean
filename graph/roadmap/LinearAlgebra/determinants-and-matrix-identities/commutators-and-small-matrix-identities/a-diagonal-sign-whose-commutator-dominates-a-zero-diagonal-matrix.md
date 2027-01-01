# A diagonal sign whose commutator dominates a zero-diagonal matrix

Let $n\ge1$ and let $B$ be a complex $n\times n$ matrix with $B_{jj}=0$ for every $j$, acting on $\mathbb C^n$ with the Euclidean norm; $\|\cdot\|$ is the operator norm. For a sign vector $s\in\{-1,1\}^n$ let $U_s$ be the diagonal matrix with entries $s_j$. Then

$$
2^{-n}\sum_{s\in\{-1,1\}^n}U_sBU_s=0,
$$

and some sign vector $s$ satisfies

$$
\|BU_s-U_sB\|\ge\|B\|.
$$

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the operator norm.

## Proof depends on

- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md): the triangle inequality for the operator norm.
- [The operator norm as the infimum of uniform bounds](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md), for the operator norm.
- Postcomposition by a linear isometry, here $U_s$, preserves the operator norm (Mathlib, `LinearIsometry.norm_toContinuousLinearMap_comp`).
- The average of $s_js_k$ over all $s\in\{-1,1\}^n$ is $1$ if $j=k$ and $0$ otherwise (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
