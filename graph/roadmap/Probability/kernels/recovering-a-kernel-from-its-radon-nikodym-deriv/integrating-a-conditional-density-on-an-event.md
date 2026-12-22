# Integrating a conditional density on an event

Let $P,Q:X\to Y$ be finite kernels and assume that $X$ is countable or the measurable space $Y$ is countably generated. At an input $x$ where $P(x)$ is absolutely continuous with respect to $Q(x)$ (every $Q(x)$-null event is $P(x)$-null), integrating the kernel Radon–Nikodym derivative of $P$ with respect to $Q$ over a measurable event $A$ against $Q(x)$ gives $P(x,A)$, the mass of $A$ at input $x$.

Source: Mathlib, [`ProbabilityTheory.Kernel.setLIntegral_rnDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/RadonNikodym.lean#L589 "ProbabilityTheory.Kernel.setLIntegral_rnDeriv").
