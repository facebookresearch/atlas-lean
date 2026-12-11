# Dimension measured by prime chains in the support

Let $R$ be a commutative ring with identity and $M$ an $R$-module. Consider the primes $\mathfrak p$ at which the localization $M_{\mathfrak p}$ is nonzero. The **support dimension** $\dim_R M$ is the supremum of the lengths of finite strictly increasing chains of such primes. A chain with $n+1$ primes has length $n$. The supremum is taken in the nonnegative integers with a bottom value $-\infty$ and a top value $+\infty$: no prime gives $-\infty$, and arbitrarily long finite chains give $+\infty$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (21.1), p. 124, for the prime-chain definition **when the module is nonzero**. That passage does not assign a dimension to the zero module. The pinned definition uses an ordered set with an explicit bottom value.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.supportDim](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L30 "Module.supportDim").
