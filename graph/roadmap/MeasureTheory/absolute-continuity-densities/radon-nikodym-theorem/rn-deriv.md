# Radon–Nikodym derivative of a measure

Let $\mu$ and $\nu$ be measures on a measurable space $X$. Consider pairs consisting
of a measure $\xi$ singular with respect to $\nu$ and a measurable function
$h:X\to[0,\infty]$ such that for every measurable $A\subseteq X$,

$$
\mu(A)=\xi(A)+\int_A h\,d\nu.
$$

Here singularity means that $\xi(B)=0$ and $\nu(X\setminus B)=0$ for some
measurable $B$. If any such pair exists, the Radon–Nikodym derivative
$d\mu/d\nu$ is the function $h$ from a chosen pair. If none exists, it is the
zero function by convention.

## Sources

- Mathlib, [`MeasureTheory.Measure.rnDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L80 "MeasureTheory.Measure.rnDeriv") (v4.36.0).
