# A vanishing exponent in one-size word-RAM time

Let $Q$ be a size-indexed problem and $a\in\mathbb R$. The bound $n^{a+o(1)}$ means that for each $\kappa\in\mathbb N$ there exist a program, a natural width slope, a real constant $C$, and a function $\eta:\mathbb N\to\mathbb R$ with $\eta(n)\to0$ as $n\to\infty$. For all natural sizes $n$, instances with every input-list magnitude at most $n^\kappa$ (excluding the header), and widths admissible for the slope at size $n$, the program has a correct run with a natural budget $t\le C(n^{a+\eta(n)}+1)$. The function $\eta$ is chosen before the instance and the width. The bound includes $n=0$ with the real-power conventions $0^0=1$ and $0^s=0$ for $s\ne0$.

## Depends on

- [Correctness of one run on a size-indexed problem](correct-one-size-word-ram-run.md)
- [Admissible word widths](admissible-word-width.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`SolvesWithin, SolvedInLittleOTime`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3315-L3360).
- Mathlib, [real powers of zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L128-L133).
