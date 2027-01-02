# Almost sure neighborhood recurrence for a conservative map

Let $X$ have a countable base for its topology and a $\sigma$-algebra containing all open sets. Let $\mu$ be a measure on $X$. Suppose $T:X\to X$ is measurable, pulls null sets back to null sets, and for each measurable set of positive measure some point in the set returns to it under a positive iterate of $T$. Then for $\mu$-almost every $x$, for every neighborhood $U$ of $x$ there are arbitrarily large positive integers $k$ with $T^k x\in U$. The exceptional set is independent of $U$.

## Sources

- [Mathlib, `MeasureTheory.Conservative.ae_frequently_mem_of_mem_nhds`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Conservative.lean#L196-L204).
