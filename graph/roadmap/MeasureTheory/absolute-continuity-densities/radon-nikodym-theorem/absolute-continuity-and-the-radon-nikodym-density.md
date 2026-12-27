# Absolute continuity and the Radon–Nikodym density

Let $\mu$ and $\nu$ be measures on a measurable space $\Omega$. Suppose $\mu$ admits a Lebesgue
decomposition relative to $\nu$. Write $f=d\mu/d\nu$ for the measurable function with values in
$[0,\infty]$ in a chosen decomposition $\mu=\xi+f\,\nu$, where $\xi$ is singular with respect to
$\nu$ (it is concentrated on a measurable $\nu$-null set).

Then $\mu\ll\nu$, meaning that every $\nu$-null set is $\mu$-null, if and only if

$$
\mu(B)=\int_B f\,d\nu \qquad\text{for every measurable } B\subseteq\Omega.
$$

## Sources

- Mathlib, [`MeasureTheory.Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean#L69-L71).
