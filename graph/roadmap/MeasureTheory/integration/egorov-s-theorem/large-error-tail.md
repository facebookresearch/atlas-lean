# Large-error tail at a fixed tolerance

Let $X$ be a set and $I$ a preordered set. Let $f_i:X\to Y$ ($i\in I$) and $g:X\to Y$ be maps into an extended pseudometric space $(Y,d)$. Given $n\in\mathbb N$ and $j\in I$, the large-error tail consists of the points $x\in X$ for which some $k\ge j$ satisfies $d(f_k(x),g(x))>r_n$, where $r_n=1/n$ for $n>0$ and $r_0=\infty$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, proof of 2.85, after (2.86), p. 64, for real sequences and good tails defined by strict closeness; the strict large-error sets and general index order here are Mathlib’s.
- [Mathlib, `MeasureTheory.Egorov.notConvergentSeq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Egorov.lean#L44-L45).
