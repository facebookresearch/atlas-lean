# Coefficientwise convergence of formal products

Let $R$ be a commutative semiring with identity, equipped with any topology.
Give $R[[t]]$ the product topology on its coefficients. Let $I$ be a linearly
ordered set in which each initial segment $\{j\in I:j\le i\}$ is finite.
For $i\in I$ let $f_i\in R[[t]]$. The order of a series is the least degree
of a nonzero coefficient, or $\infty$ for the zero series.

Suppose the orders tend to infinity. For nonempty $I$ this means that for
every integer $d\ge 0$ there is an $i_0\in I$ such that
$\operatorname{ord}(f_i)>d$ whenever $i\ge i_0$; for empty $I$ it is automatic.
Then there exists a series $g\in R[[t]]$ such that

$$
\prod_{i\in F}(1+f_i)\longrightarrow g
$$

as $F$ ranges over the finite subsets of $I$ directed by inclusion. This is
convergence in each degree, not a claim of uniqueness for arbitrary topologies.
For $I=\varnothing$ the sole finite product is $1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/PowerSeries/PiTopology.lean`, lines 191–216, `PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top`.
