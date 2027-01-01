# Square integrability and the squared norm

Let $\mu$ be a measure on a measurable space $X$ and let $E$ be a normed additive commutative group. Suppose that $f:X\to E$ is almost everywhere strongly measurable with respect to $\mu$, meaning that it agrees almost everywhere with the pointwise limit of a sequence of measurable simple functions. Then

$$
f\in L^2(\mu;E)\quad\Longleftrightarrow\quad x\mapsto\|f(x)\|^2\text{ is integrable with respect to }\mu.
$$

Here membership in $L^2$ means that the $L^2$ seminorm of $f$ is finite.

## Sources

- Mathlib, [`MeasureTheory.memLp_two_iff_integrable_sq_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean#L45 "MeasureTheory.memLp_two_iff_integrable_sq_norm").
