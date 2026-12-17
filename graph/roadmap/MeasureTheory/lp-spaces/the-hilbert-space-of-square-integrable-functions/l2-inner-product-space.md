# $L^2$ is an inner product space

Let $\mu$ be a measure on a set $\alpha$ with a σ-algebra, let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and let $E$ be an inner product space over $\mathbb{K}$ whose inner product is conjugate-linear in its first argument and linear in its second. The space $L^2(\alpha, E; \mu)$ of almost-everywhere classes of square-integrable functions, with the inner product

$$\langle f,g\rangle=\int_\alpha\langle f(a),g(a)\rangle\,d\mu(a),$$

a Bochner integral of representatives, is an inner product space over $\mathbb{K}$: this inner product is conjugate-symmetric, additive and conjugate-homogeneous in its first argument, and the real part of $\langle f,f\rangle$ is $\|f\|_2^2$ for the $L^2$ norm $\|f\|_2=\big(\int_\alpha\|f\|^2\,d\mu\big)^{1/2}$.

## Sources

- [Mathlib, `MeasureTheory.L2.innerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean#L191-L195).
