# Degenerate cubical chains have vanishing integral and degenerate boundary

Let $U$ be an open subset of $\mathbb{R}^n$ and let $k \ge 0$ be an integer. A $k$-cube in $U$ is a smooth map $c:[0,1]^k \to U$; for $k=0$ a $0$-cube is a point $x \in U$, written $\{x\}$. A $k$-chain in $U$ is a finite real linear combination of $k$-cubes with real coefficients.

For $k \ge 1$, a $k$-cube $c$ is degenerate if $c(t_1,\dots,t_k)$ is independent of $t_i$ for some $i$ with $1 \le i \le k$. A $k$-chain is degenerate if it is a linear combination of degenerate $k$-cubes. There are no non-zero degenerate $0$-chains.

Let $\alpha$ be a [$k$-form](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md) on $U$. For $k \ge 1$ the pullback $c^*(\alpha)$ is a $k$-form on $[0,1]^k$, hence $h(t)\,dt_1\wedge\cdots\wedge dt_k$ for a function $h:[0,1]^k \to \mathbb{R}$, and the integral of $\alpha$ over $c$ is $\int_c \alpha = \int_{[0,1]^k} h$. For $k = 0$ the integral of a function $f$ over $\{x\}$ is $f(x)$. The integral extends linearly to chains.

For $k \ge 1$, $i = 1,\dots,k$ and $\rho \in \{0,1\}$, the face $c_{i,\rho}:[0,1]^{k-1} \to U$ is $c_{i,\rho}(t_1,\dots,t_{k-1}) = c(t_1,\dots,t_{i-1},\rho,t_i,\dots,t_{k-1})$. The boundary of a $k$-cube with $k \ge 1$ is $\partial c = \sum_{i=1}^k (-1)^i (c_{i,0} - c_{i,1})$, and the boundary of a $0$-cube is $0$; the boundary extends linearly to chains.

If $\alpha$ is a $k$-form on $U$ and $c$ is a degenerate $k$-chain in $U$, then $\int_c \alpha = 0$. If $c$ is a degenerate $k$-chain in $U$ with $k \ge 1$, then $\partial c$ is a degenerate $(k-1)$-chain; for $k = 1$ this says $\partial c = 0$.

## Depends on

- [Smooth global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md)

## Proof depends on

None.

## Sources

- Reyer Sjamaar, Manifolds and Differential Forms, Cornell University lecture notes, revised 2017, [manifold.pdf](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf): §5.3, Lemma 5.5 and Lemma 5.9, pp. 68–70.
