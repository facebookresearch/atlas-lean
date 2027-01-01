# The kernel Radon–Nikodym derivative is almost everywhere finite

Let $P,Q:X\to Y$ be finite kernels (the total masses $P(x, Y)$ are bounded by one constant for all inputs $x$, and so are the masses $Q(x, Y)$), and assume that $X$ is countable or the measurable space $Y$ is countably generated. Then for every input $x \in X$, the kernel Radon–Nikodym derivative of $P$ with respect to $Q$ satisfies $\frac{dP}{dQ}(x, y) \ne \infty$ for $Q(x)$-almost every $y \in Y$.

Source: Mathlib, [`ProbabilityTheory.Kernel.rnDeriv_ne_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/RadonNikodym.lean#L561 "ProbabilityTheory.Kernel.rnDeriv_ne_top").
