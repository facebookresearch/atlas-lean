# Krull dimension of the support of a module

Let $R$ be a commutative ring with identity and $M$ an $R$-module. Consider the primes $\mathfrak p$ at which the localization $M_{\mathfrak p}$ is nonzero. The **support dimension** $\dim_R M$ is the supremum of the lengths of finite strictly increasing chains of such primes. A chain with $n+1$ primes has length $n$. The supremum is taken in the nonnegative integers with a bottom value $-\infty$ and a top value $+\infty$: no prime gives $-\infty$, and arbitrarily long finite chains give $+\infty$.

## Idea

Only primes at which the module remains nonzero enter its support dimension. For finite modules the annihilator makes that dimension accessible through a quotient ring.

Related reading: [Support of a module](../../../modules/module-support.md), [Krull dimension of a commutative semiring](../krull-dimension.md), [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../../depth-and-regular-sequences/depth-at-most-dimension.md).

## Statements

- [Dimension measured by prime chains in the support](prime-chains-in-the-support.md)
- [Bottom support dimension characterizes the zero module](empty-support-and-bottom-dimension.md)
- [Dimension of a finite module from its annihilator](quotient-by-the-annihilator.md)
- [The support dimension of a quotient ring as a module](dimension-of-a-cyclic-quotient.md)
- [Module support dimension is bounded by ring dimension](bound-by-the-ring-dimension.md)
- [An injection cannot decrease support dimension](dimension-under-an-injection.md)
- [A surjection cannot increase support dimension](dimension-under-a-surjection.md)
- [Support of a zero-dimensional module over a local ring](dimension-zero-over-a-local-ring.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013: (13.26) and (13.27), p. 80, for support by localization and the annihilator formula for a finitely generated module; (13.35), p. 81, for empty support exactly when the module vanishes. Stability under specialization is posed as an exercise in (13.33), p. 81 (solution, p. 208). Section (21.1), p. 124, defines dimension by support chains for nonzero modules only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [support dimension and its bottom value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L29-L42); the value $-\infty$ for empty support is the Mathlib convention.
