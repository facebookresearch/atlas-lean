# Integrability against a nonzero finite multiple of a measure

Let $\mu$ be a measure on a measurable space $X$, let $c\in[0,\infty]$ with
$c\ne0$ and $c\ne\infty$, and let $f:X\to E$. Here $E$ is an additive monoid
with a topology and a continuous map $\|\cdot\|_e:E\to[0,\infty]$ satisfying
$\|0\|_e=0$ and $\|x+y\|_e\le\|x\|_e+\|y\|_e$, such as $\mathbb R$ or any
normed additive group. Then $f$ is integrable with respect to
$c\mu$ if and only if it is integrable with respect to $\mu$. Integrable
means almost everywhere strongly measurable with $\int\|f\|_e\,d\mu<\infty$,
the integral being the nonnegative integral.

## Sources

- Mathlib, [`MeasureTheory.integrable_smul_measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L355 "MeasureTheory.integrable_smul_measure") (v4.36.0).
