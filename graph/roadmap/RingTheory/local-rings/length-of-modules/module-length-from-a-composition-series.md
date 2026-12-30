# Module length from a composition series

Let $R$ be a ring with identity, not necessarily commutative, and let $M$ be a left $R$-module. Suppose a finite chain of submodules

$$
0=M_0\subsetneq M_1\subsetneq\cdots\subsetneq M_n=M
$$

is a composition series: for each $i<n$ no submodule lies strictly between $M_i$ and $M_{i+1}$. Then

$$
n=\ell_R(M),
$$

where the [length of the module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md) is the supremum of the numbers of strict inclusions in finite chains of submodules, with value $+\infty$ for unbounded lengths. The number $n$ counts inclusions, not terms. For $M=0$ the chain consists of a single term and $n=0$.

## Sources

- Mathlib, [`Module.length_compositionSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L65 "Module.length_compositionSeries").
