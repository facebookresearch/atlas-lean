# Egorov convergence on a finite-measure region

In a measure space $(X,\mathcal S,\mu)$, take $S\in\mathcal S$ with $\mu(S)<\infty$. Let the indices form a nonempty countable partially ordered set $I$ in which any two elements have a least upper bound. Let $f_i:X\to Y$ ($i\in I$) and $g:X\to Y$ be maps into an extended pseudometric space $(Y,d)$. Assume each error map $x\mapsto d(f_i(x),g(x))$ is measurable into the extended nonnegative reals with their Borel σ-algebra. Outside a $\mu$-null set, assume that $x\in S$ implies $f_i(x)\to g(x)$ along the upper tails of $I$. Given $0<\varepsilon\le\infty$, there exists a measurable $T\subseteq S$ such that $\mu(T)\le\varepsilon$ and the convergence is uniform on $S\setminus T$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, 2.85, p. 63, for the full finite measure space and real-valued measurable sequences. Mathlib’s local statement assumes measurability of the distances, and concludes a non-strict exceptional-measure bound.
- [Mathlib, `MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Egorov.lean#L201-L205).
