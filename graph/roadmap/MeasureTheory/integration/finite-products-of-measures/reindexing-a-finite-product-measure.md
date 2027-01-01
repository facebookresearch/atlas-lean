# Reindexing a finite product measure

Let $e\colon J\to I$ be a bijection of finite sets. For each $i\in I$, let $X_i$ be a measurable space with a $\sigma$-finite measure $\mu_i$. Give both products their product $\sigma$-algebras. Define the reindexing map

$$
R_e\colon \prod_{j\in J}X_{e(j)}\longrightarrow\prod_{i\in I}X_i,
\qquad (R_e x)_{e(j)}=x_j\quad(j\in J).
$$

Then $R_e$ is measurable and sends the source product measure to the target product measure. In pushforward notation,

$$
(R_e)_*\Bigl(\bigotimes_{j\in J}\mu_{e(j)}\Bigr)=\bigotimes_{i\in I}\mu_i.
$$

The index sets may both be empty. In that case $R_e$ sends the empty tuple to itself.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`MeasureTheory.measurePreserving_piCongrLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L734-L741 "MeasureTheory.measurePreserving_piCongrLeft").
