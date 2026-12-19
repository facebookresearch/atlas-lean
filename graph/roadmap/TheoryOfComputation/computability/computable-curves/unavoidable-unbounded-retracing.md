# Every computable parametrization of the Gu–Lutz–Mayordomo curve has unbounded retracing

Let $\mathbf a,\mathbf v,\mathbf s:[0,1]\to\mathbb R^2$ be the acceleration, velocity and position of the Gu–Lutz–Mayordomo construction, and let $\Gamma=\mathbf s([0,1])$. Then:

1. All three functions are Lipschitz and polynomial-time computable, hence continuous and bounded.
2. The total length traveled by $\mathbf s$, **including retracings**, is finite and polynomial-time computable.
3. The image $\Gamma$ is simple and rectifiable. It is smooth except at one endpoint: it has a tangent at every interior point and a one-sided tangent at the other endpoint, varying continuously along the curve.
4. Every computable parametrization $f:[a,b]\to\mathbb R^2$ of $\Gamma$ has unbounded retracing. For every positive integer $m$ there are pairwise disjoint closed subintervals $I_0,\ldots,I_m$ of $[a,b]$ such that $f(I_0)$ has positive length and $f(I_i)=f(I_0)$ for $1\le i\le m$.

## Depends on

- [The Gu–Lutz–Mayordomo plane curve](gu-lutz-mayordomo-plane-curve.md)
- [Computable parametrizations in the bit model](bit-computable-parametrizations.md)
- [Intrinsic length of a simple curve](intrinsic-length-of-a-simple-curve.md)

## Proof depends on

- [Geometry and halting reduction for the Gu–Lutz–Mayordomo curve](geometry-and-halting-reduction.md)

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [Theorem 3.2; §§1–2 for smoothness and unbounded retracing](https://arxiv.org/abs/0802.4312v2).
