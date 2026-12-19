# Integral against a multiple of a measure

Let $\mu$ be a measure on a measurable space $X$, let $G$ be a real normed
space, and let $c\in[0,\infty]$. For every function $f:X\to G$, with no
integrability or measurability assumption,

$$
\int f\,d(c\mu)=c\int f\,d\mu,
$$

where both integrals are Bochner integrals (zero for a function that is not
integrable) and $c$ is read as a real number, with $\infty$ read as $0$.

$G$ need not be complete. When it is not, the Bochner integral of every
$G$-valued function is zero by convention, even for an integrable function, so
the identity then reads $0=0$.

## Sources

- Mathlib, [`MeasureTheory.integral_smul_measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1058 "MeasureTheory.integral_smul_measure") (v4.36.0).
