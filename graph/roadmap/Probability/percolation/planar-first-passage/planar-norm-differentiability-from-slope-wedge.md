# Extending differentiability of a planar norm from the slope wedge

Let $\mu$ be a norm on $\mathbb R^2$ invariant under coordinate swap, so $\mu(x,y)=\mu(y,x)$. Suppose that for every $s\in[-1,1]$ the left and right derivatives of $u\mapsto\mu(1,s+u)$ at zero agree. Then $\mu$ is Fréchet differentiable at every nonzero vector of $\mathbb R^2$.

## Depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md).

## Proof

Set $F(s)=\mu(1,s)$ for all real $s$. The derivative hypothesis gives a two-sided derivative of $F$ at each $s\in[-1,1]$. At a nonzero point $(x,y)$ with $|y|\le |x|$, one has $x\ne0$ and $y/x\in[-1,1]$. On the open set where the first coordinate does not vanish, norm homogeneity gives

$$
\mu(x',y')=|x'| F(y'/x').
$$

The product and chain rules give Fréchet differentiability at $(x,y)$, since $|x'|$ and the ratio are smooth locally and $F$ is differentiable at $y/x$. The formula holds in an open neighborhood even when $|y|=|x|$; a derivative within only the wedge would not suffice. If $|x|<|y|$, apply this argument at $(y,x)$ and compose with the linear coordinate swap, using its invariance. This gives no assertion at the origin.

## Sources

- OpenAI, [`differentiable_away_of_noCornerWedge`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/AnalyticSpecialization.lean#L9-L47), and [`differentiableAt_of_equal_extreme_slopes`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/FirstPassage/LocalDifferentiability.lean#L11-L64) for the local product and chain rule argument. This is the analytic step used in the [checked Gamma differentiability theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean#L20-L27); see the [GammaPassage certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L6591-L6626).
