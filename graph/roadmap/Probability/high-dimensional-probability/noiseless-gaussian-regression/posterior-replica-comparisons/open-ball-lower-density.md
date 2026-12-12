# Open-ball lower density for a Gaussian label map

For natural $d,k$, an array $A$ of $k$ rows in $\mathbb R^d$, a measure $\nu$ on $\mathbb R^d$ and $y\in\mathbb R^k$, put $r_n=1/(n+1)$ for $n=0,1,\dots$. Define the open-ball lower density at $(A,y)$ by

$$
D_{\mathrm{ball}}(A,y)=\liminf_{n\to\infty}
\operatorname{vol}_k\{v:\|v\|_2<r_n\}^{-1}\,\nu\{x:\|Ax-y\|_2<r_n\}.
$$

The limit inferior, inverse and product are in the extended nonnegative reals, and the inverse is taken before multiplication. Balls are open and the norm is Euclidean, not a coordinate maximum.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None.

## Sources

- [Pinned norm and open-ball formula](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L215-L221)
