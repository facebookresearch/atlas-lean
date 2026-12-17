# Inner product on $L^2$ as an integral

Let $\mu$ be a measure on a set $\alpha$ with a σ-algebra, let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and let $E$ be an inner product space over $\mathbb{K}$ whose inner product $\langle\cdot,\cdot\rangle$ is conjugate-linear in its first argument and linear in its second. For $f$ and $g$ in the space $L^2(\alpha, E; \mu)$ of almost-everywhere classes of square-integrable functions,

$$\langle f,g\rangle=\int_\alpha\langle f(a),g(a)\rangle\,d\mu(a),$$

where on the right $f$ and $g$ stand for representatives of the two classes and the integral is the Bochner integral. For $E=\mathbb{K}=\mathbb{C}$ the inner product is $\langle z,w\rangle=\overline{z}\,w$, so that $\langle f,g\rangle=\int_\alpha\overline{f}\,g\,d\mu$.

## Sources

- [Mathlib, `MeasureTheory.L2.inner_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean#L136-L137).
