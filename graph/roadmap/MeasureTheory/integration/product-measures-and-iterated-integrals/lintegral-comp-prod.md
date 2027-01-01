# Tonelli's theorem for a measure and a kernel

Let $X,Y$ be measurable spaces, $\mu$ an s-finite measure on $X$ and $K$
an s-finite kernel from $X$ to $Y$. Write $\mu\otimes K$ for their
[joint measure](measure-kernel-product.md). Here $\mu$ is a countable sum
of finite measures and $K$ is a countable sum of kernels each having
uniformly bounded total mass.

For every $f:X\times Y\to[0,\infty]$ measurable for the product σ-algebra,

$$
\int_{X\times Y} f\,d(\mu\otimes K)
=\int_X\left(\int_Y f(x,y)\,K(x,dy)\right)\mu(dx).
$$

The integrals may be infinite.

## Sources

- Mathlib, [`MeasureTheory.Measure.lintegral_compProd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean#L182-L186).
