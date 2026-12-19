# The boundary of a boundary is zero for cubical chains

Let $U$ be an open subset of $\mathbb{R}^n$ and let $k \ge 0$ be an integer. A $k$-cube in $U$ is a smooth map $c:[0,1]^k \to U$; for $k=0$, $[0,1]^0$ is a point and a $0$-cube is a point $x \in U$, written $\{x\}$. A $k$-chain in $U$ is a finite real linear combination $c = \sum_q a_q c_q$ of $k$-cubes $c_q$ with coefficients $a_q \in \mathbb{R}$.

For $k \ge 1$, $i = 1,\dots,k$ and $\rho \in \{0,1\}$, the face $c_{i,\rho}:[0,1]^{k-1} \to U$ inserts $\rho$ in slot $i$:

$$c_{i,\rho}(t_1,\dots,t_{k-1}) = c(t_1,\dots,t_{i-1},\rho,t_i,\dots,t_{k-1}).$$

The boundary of a $k$-cube $c$ with $k \ge 1$ is the $(k-1)$-chain

$$\partial c = \sum_{i=1}^k (-1)^i (c_{i,0} - c_{i,1}),$$

and the boundary of a $0$-cube is $0$ by convention. The boundary extends linearly to chains by $\partial(\sum_q a_q c_q) = \sum_q a_q \partial c_q$.

Then $\partial(\partial c) = 0$ for every $k$-chain $c$ in $U$. For $k = 0$ and $k = 1$ this holds by the convention that $\partial = 0$ in degree zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- Reyer Sjamaar, Manifolds and Differential Forms, Cornell University lecture notes, revised 2017, [manifold.pdf](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf): §5.2, Proposition 5.4, pp. 64–68.
