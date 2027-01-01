# Measurability of a parameter-dependent kernel integral

Let $X$ and $Y$ be measurable spaces and $K$ an s-finite kernel from $X$
to $Y$, that is, a countable sum of kernels each having uniformly bounded
total mass. If $f:X\times Y\to[0,\infty]$ is measurable for the product
σ-algebra, then

$$
x\longmapsto\int_Y f(x,y)\,K(x,dy)
$$

is measurable from $X$ to $[0,\infty]$ with its Borel σ-algebra.

## Sources

- Mathlib, [`Measurable.lintegral_kernel_prod_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/MeasurableLIntegral.lean#L103-L117).
