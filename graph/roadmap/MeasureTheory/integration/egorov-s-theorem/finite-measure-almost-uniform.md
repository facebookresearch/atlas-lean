# Egorov convergence on a finite measure space

Let $(X,\mathcal S,\mu)$ have finite total measure, and let the indices form a nonempty countable partially ordered set $I$ in which any two elements have a least upper bound. Let $f_i:X\to Y$ ($i\in I$) and $g:X\to Y$ be maps into an extended pseudometric space $(Y,d)$. For each $i$, assume $f_i$ agrees $\mu$-almost everywhere with a pointwise limit of a sequence of finite-range maps with measurable fibers. Suppose that for $\mu$-almost every $x$, $f_i(x)$ tends to $g(x)$ along the upper tails of $I$. Given $0<\varepsilon\le\infty$, there is $T\in\mathcal S$ with $\mu(T)\le\varepsilon$ such that $f_i$ tends to $g$ uniformly on $X\setminus T$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, 2.85, p. 63, for pointwise convergence of measurable real functions everywhere on a finite measure space and exceptional measure strictly below the tolerance; the formulation here is Mathlib’s.
- [Mathlib, `MeasureTheory.tendstoUniformlyOn_of_ae_tendsto'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Egorov.lean#L264-L271).
