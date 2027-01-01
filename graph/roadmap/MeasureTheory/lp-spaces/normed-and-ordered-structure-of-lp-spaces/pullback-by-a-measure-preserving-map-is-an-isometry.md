# Pullback by a measure-preserving map is an isometry on $L^p$

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be measure spaces. Let $\varphi:X\to Y$ be measurable and satisfy $\mu(\varphi^{-1}(B))=\nu(B)$ for every $B\in\mathcal B$. Let $E$ be a normed additive commutative group and $1\le p\le\infty$.

In [The space $L^p$ of a measure](lp-space-of-a-measure/lp.md) with values in $E$, functions are almost everywhere strongly measurable with finite $L^p$ norm, identified up to almost everywhere equality. At $p=\infty$ the norm is the essential supremum of the pointwise norm.

The pullback $\varphi^*:L^p(\nu;E)\to L^p(\mu;E)$, $[g]\mapsto[g\circ\varphi]$, preserves distances. For every $g,h\in L^p(\nu;E)$,

$$
\|\varphi^*g-\varphi^*h\|_{L^p(\mu;E)}=\|g-h\|_{L^p(\nu;E)}.
$$

Surjectivity is not part of the isometry assertion.

## Sources

- Mathlib, [`MeasureTheory.Lp.isometry_compMeasurePreserving`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L652-L654 "MeasureTheory.Lp.isometry_compMeasurePreserving"), with [the pullback on classes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L629-L645 "MeasureTheory.Lp.compMeasurePreserving").
