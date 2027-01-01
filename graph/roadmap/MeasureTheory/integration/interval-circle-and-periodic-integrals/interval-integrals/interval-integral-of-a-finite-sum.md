# Interval integral of a finite sum

Let $E$ be a real normed vector space, $\mu$ a Borel measure on $\mathbb R$, and $a,b\in\mathbb R$. Let $s$ be a finite subset of an index set $I$ and let $f_i:\mathbb R\to E$ for $i\in I$. Suppose that for each $i\in s$, the function $f_i$ is integrable with respect to $\mu$ on both $(a,b]$ and $(b,a]$. Then

$$
\int_a^b \left(\sum_{i\in s} f_i(x)\right)\,d\mu(x)
= \sum_{i\in s} \int_a^b f_i(x)\,d\mu(x).
$$

Each oriented integral is the Bochner integral over $(a,b]$ minus the one over $(b,a]$. There is no order restriction on the endpoints. Both sides are zero if $a=b$ or $s$ is empty. Completeness of $E$ is not required: when $E$ is incomplete the Bochner integrals are zero by convention.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`intervalIntegral.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L785-L789), with [`IntervalIntegrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L73-L74) and [`intervalIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L664-L665). See also [zero integrands and equal endpoints](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L682-L689) and [`MeasureTheory.integral_of_not_completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L214-L216).
