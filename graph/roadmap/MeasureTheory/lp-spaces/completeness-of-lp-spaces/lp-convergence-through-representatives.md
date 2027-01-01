# $L^p$ convergence through representatives

Let $(X,\mathcal M,\mu)$ be a measure space, $E$ a normed additive commutative group and $1\le p\le\infty$. Let $\mathcal F$ be a filter on an index set $I$. Suppose that $f:X\to E$ and every $f_i:X\to E$ for $i\in I$ are almost everywhere strongly measurable with finite $L^p(\mu)$ seminorm.

Write $[g]$ for the class of $g$ modulo equality almost everywhere. Along $\mathcal F$,

$$
[f_i]\longrightarrow[f]\text{ in }L^p(\mu;E)
\quad\Longleftrightarrow\quad
\|f_i-f\|_{p,\mu}\longrightarrow 0\text{ in }[0,\infty].
$$

On the right the seminorm is taken on the given functions. It is the $p$th root of the integral of the $p$th power of the pointwise norm for finite $p$, and the essential supremum of that norm for $p=\infty$.

## Sources

- Mathlib, [`MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean#L133 "MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''").
