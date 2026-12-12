# Border-Jordan separable star-shaped preferences

In multidimensional voting with separable star-shaped preferences, unanimous strategy-proof rules split into one-dimensional median rules with phantom voters, but once all quadratic preferences, including non-separable ones, are admitted, only dictatorships remain.

**Setting.** Alternatives are points of $\mathbb R^k$ with $k\ge 1$, and $N=\{1,\dots,n\}$. A preference with ideal point $\tau$ is *star-shaped* if $\tau+\lambda(x-\tau)$ is strictly preferred to $x$ for every $x\ne\tau$ and $0\le\lambda<1$; it is *separable* if the ranking of the $j$-th coordinate does not depend on the other coordinates. A *quadratic* preference has utility $-(x-\tau)^{\top}A(x-\tau)$ with $A$ symmetric positive definite. A rule $f$ is *unanimous* if $f=\tau$ whenever all ideal points equal $\tau$, and strategy-proof as usual. A *min-max rule* on the line has the form below, with coefficients $\alpha_S\in\mathbb R\cup\{\pm\infty\}$ nonincreasing in $S$, $\alpha_{\emptyset}=+\infty$ and $\alpha_N=-\infty$; it is a generalized median with phantom voters (see [Generalized median voter scheme](generalized-median-voter-scheme.md)):

$$
g(x_1,\dots,x_n)=\min_{S\subseteq N}\max\bigl(\{\alpha_S\}\cup\{x_i : i\in S\}\bigr).
$$

**Theorem (Border-Jordan 1983).**

1. On the domain of separable star-shaped preferences, $f$ is unanimous and strategy-proof iff $f=(f_1,\dots,f_k)$ where each $f_j$ is a min-max rule applied to the $j$-th coordinates of the ideal points.
2. If $k\ge 2$, on the domain of all quadratic preferences every unanimous strategy-proof rule is dictatorial.

## Expansion

- With separable star-shaped preferences, show a unanimous strategy-proof rule depends only on ideal points and decomposes coordinate by coordinate.
- On each coordinate, apply the one-dimensional characterization of unanimous strategy-proof rules on single-peaked preferences to get min-max form with phantom values.
- For quadratic preferences, use non-separable ellipsoidal indifference sets to couple coordinates and show the decisive structure collapses to one voter.

## Depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Proof depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Sources

- [Border and Jordan (1983), Straightforward elections, unanimity and phantom voters, Review of Economic Studies 50, 153-170](https://doi.org/10.2307/2296962)
