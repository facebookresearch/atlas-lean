# Measurability of a large-error tail

Let $X$ be a measurable space and $I$ a countable preordered set. Let $f_i:X\to Y$ ($i\in I$) and $g:X\to Y$ be maps into an extended pseudometric space $(Y,d)$. For $n\in\mathbb N$ put $r_n=1/n$ if $n>0$ and $r_0=\infty$. For $j\in I$, write $B_{n,j}=\{x\in X:\exists k\in I,\ k\ge j,\ d(f_k(x),g(x))>r_n\}$. If every map $x\mapsto d(f_i(x),g(x))$ is measurable into the Borel extended nonnegative reals, then $B_{n,j}$ is measurable for every $n$ and $j$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, proof of 2.85, after (2.86), p. 64, for real sequences and good tails defined by strict closeness; the strict large-error sets and general index order here are Mathlib’s.
- [Mathlib, `MeasureTheory.Egorov.measurableSet_notConvergentSeq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Egorov.lean#L69-L72).
