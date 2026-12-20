# Approximation in measure by a generating ring

Let $\mu$ be a finite measure on $(X,\mathcal F)$. Let $\mathcal R$ be a family of subsets of $X$ containing $\varnothing$ and closed under binary unions and set differences. Assume $\mathcal F=\sigma(\mathcal R)$ and that some countable subfamily $\mathcal D\subseteq\mathcal R$ satisfies

$$
\mu\left(X\setminus\bigcup_{D\in\mathcal D}D\right)=0.
$$

For each $A\in\mathcal F$ and each extended real $0<\varepsilon\le+\infty$, there is a set $B\in\mathcal R$ with

$$
\mu(B\mathbin{\triangle}A)<\varepsilon,
\qquad B\mathbin{\triangle}A=(B\setminus A)\cup(A\setminus B).
$$

## Sources

- Mathlib, [`MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/MeasuredSets.lean#L86-L90), with the ring conditions in [`MeasureTheory.IsSetRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/SetSemiring.lean#L70-L73).
