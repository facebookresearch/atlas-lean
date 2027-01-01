# Joint measure of a measure and a kernel

Let $X$ and $Y$ be measurable spaces, $\mu$ a measure on $X$ and $K$ a
kernel from $X$ to $Y$. Thus $K(x,\cdot)$ is a measure, and $x\mapsto K(x,B)$
is measurable for every measurable $B\subseteq Y$.

For s-finite $\mu$ and $K$, their **composition-product** $\mu\otimes K$
is the measure on the product σ-algebra of $X\times Y$ given by

$$
(\mu\otimes K)(E)=\int_X K(x,\{y:(x,y)\in E\})\,\mu(dx)
$$

for every measurable $E$. Here s-finite means a countable sum of finite
measures or of finite kernels, respectively. Each finite kernel in the sum
has a finite bound on its total mass uniform in $x$. If either $\mu$ or $K$
is not s-finite, Mathlib defines the composition-product to be zero.

## Sources

- Mathlib, [`MeasureTheory.Measure.compProd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean#L40-L62), including the two zero conventions and `compProd_apply`.
