# Inner product of two indicators in $L^2$

Let $\mu$ be a measure on a measurable space $\Omega$, and let $\mathbb K$ be
$\mathbb R$ or $\mathbb C$. For measurable sets $A,B\subseteq\Omega$ with
$\mu(A)<\infty$ and $\mu(B)<\infty$, write $\mathbf{1}_A$ and $\mathbf{1}_B$
for the classes of their $\mathbb K$-valued indicator functions in
$L^2(\Omega,\mu;\mathbb K)$. Then

$$
\langle \mathbf{1}_A,\mathbf{1}_B\rangle = \mu(A\cap B),
$$

where the measure of the intersection is read as a scalar in $\mathbb K$.

## Sources

- Mathlib, [`MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean#L242).
