# Persistent large errors form a null set

Let $\mu$ be a measure on $X$, let $S\subseteq X$, and let $I$ be a nonempty partially ordered set with binary least upper bounds. Let $f_i:X\to Y$ ($i\in I$) and $g:X\to Y$ be maps into an extended pseudometric space $(Y,d)$. For $n\in\mathbb N$ put $r_n=1/n$ if $n>0$ and $r_0=\infty$. For $j\in I$, write $B_{n,j}=\{x\in X:\exists k\in I,\ k\ge j,\ d(f_k(x),g(x))>r_n\}$. Assume that for $\mu$-almost every $x$, if $x\in S$ then $f_i(x)\to g(x)$ along the upper tails of $I$. For every $n$ the set $S\cap\bigcap_{j\in I} B_{n,j}$ has outer measure zero for $\mu$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, proof of 2.85, (2.86), p. 64, for pointwise convergence everywhere of a real sequence. The null-set conclusion for almost-everywhere convergence and the stated index order are from Mathlib.
- [Mathlib, `MeasureTheory.Egorov.measure_inter_notConvergentSeq_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Egorov.lean#L56-L58).
