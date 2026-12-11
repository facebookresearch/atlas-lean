# Exact threshold stability of a generalized Pareto law

Suppose $X$ has GPD CDF $H_{\xi,\beta}$ with $\xi\in\mathbb R$, $\beta>0$. For any $u\ge0$ with $\beta+\xi u>0$, the event $X>u$ has positive probability. Its excess has exactly the same shape and updated scale: for every real $y$,

$$
\Pr(X-u\le y\mid X>u)=H_{\xi,\,\beta+\xi u}(y).
$$

## Proof route

For $y<0$ both sides vanish. For $y\ge0$ take the ratio of the survival probabilities at $u+y$ and $u$. When $\xi=0$ the ratio is $e^{-y/\beta}$. When $\xi\ne0$ and $u+y$ is inside the support, factor

$$
1+\xi(u+y)/\beta=(1+\xi u/\beta)\bigl(1+\xi y/(\beta+\xi u)\bigr).
$$

For $\xi<0$ the remaining upper endpoint is $-\beta/\xi-u=-(\beta+\xi u)/\xi$; at and above it both CDFs equal one. At $u=-\beta/\xi$ itself conditioning would divide by zero. For example, $\xi=-1,\beta=2,u=1$ leaves a uniform excess on $[0,1]$, with unit scale, not scale two. Exact closure here assumes a GPD parent; it is not the high-threshold approximation for a general parent.

## Depends on

- [Generalized Pareto CDF](threshold-gpd.md)
- [Conditional excess CDF](threshold-excesses.md)

## Proof depends on

- [Generalized Pareto CDF](threshold-gpd.md)
- [Conditional excess CDF](threshold-excesses.md)

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.2.1, Example 5.14, parts 1–2](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=25)
- [QRM Tutorial, *Extreme value theory*, Definition 5.13](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24)
