# Support dimension after avoiding minimal primes

Let $R$ be a commutative ring with identity and $M$ a finitely generated $R$-module. Suppose $x\in R$ belongs to no prime ideal minimal among those containing the annihilator $\operatorname{Ann}_R(M)=\{a\in R:aM=0\}$. Then

$$
\dim_R(M/xM)+1\leq \dim_R M.
$$

Here $xM=\{xm:m\in M\}$. For an $R$-module $N$, the [support dimension](../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md) $\dim_R N$ is the supremum of the lengths of finite chains of strictly increasing prime ideals $\mathfrak p$ with $N_{\mathfrak p}\ne 0$. Length counts strict inclusions. Empty support gives $-\infty$, and unbounded lengths give $+\infty$. Adding one leaves either infinity unchanged.

The inequality includes $M/xM=0$. If $M=0$, there is no prime over its annihilator, so the hypothesis on $x$ is vacuous.

## Sources

- Mathlib, [`Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Regular.lean#L80 "Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes").
