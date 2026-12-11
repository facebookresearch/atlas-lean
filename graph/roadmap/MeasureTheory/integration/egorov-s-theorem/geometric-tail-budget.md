# A cutoff for a geometric exceptional-set budget

Let $\mu$ be a measure on $X$. Suppose $S$ is measurable for its completion and $\mu(S)<\infty$. Let the indices form a nonempty countable partially ordered set $I$ in which any two elements have a least upper bound. Let $f_i:X\to Y$ ($i\in I$) and $g:X\to Y$ be maps into an extended pseudometric space $(Y,d)$. For $n\in\mathbb N$ put $r_n=1/n$ if $n>0$ and $r_0=\infty$. For $j\in I$, write $B_{n,j}=\{x\in X:\exists k\in I,\ k\ge j,\ d(f_k(x),g(x))>r_n\}$. Assume each map $x\mapsto d(f_i(x),g(x))$ has a measurable representative up to $\mu$-almost everywhere equality, using the Borel σ-algebra on $[0,\infty]$. Outside a $\mu$-null set, assume $f_i(x)\to g(x)$ along the upper tails whenever $x\in S$. For each $n\in\mathbb N$ and $0<\varepsilon\le\infty$ there is $j\in I$ with $\mu^*(S\cap B_{n,j})\le\varepsilon 2^{-n}$, where $\mu^*$ is the outer measure of $\mu$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, proof of 2.85, (2.87), p. 64, for a real sequence and a strict geometric error bound. The non-strict estimate and the general hypotheses here are Mathlib’s.
- [Mathlib, `MeasureTheory.Egorov.exists_notConvergentSeq_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Egorov.lean#L96-L100).
