# Doob's $L^2$ maximal inequality for right-continuous martingales

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $M=(M_t)_{t\ge0}$ a real martingale with right-continuous paths. If $T\ge0$ and $\mathbb E M_T^2<\infty$, then

$$\mathbb E\Bigl[\sup_{0\le t\le T}M_t^2\Bigr]\le4\,\mathbb E\bigl[M_T^2\bigr].$$

## Depends on

- [Martingales indexed by a preordered set](../martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)

## Proof depends on

- [Doob's finite-horizon $L^2$ maximal inequality in discrete time](../doob-s-maximal-inequalities/doob-sq-maximal-ineq.md)
- [Measurability of countable suprema](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Monotone convergence for nonnegative measurable functions](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

- Square integrability of $M_t$ for $0\le t\le T$ (`MeasureTheory.Martingale.condExp_ae_eq`, `MeasureTheory.MemLp.condExp`).
- The martingale property of $(M_{t_k})_{k=0}^n$ for the filtration $(\mathcal F_{t_k})_{k=0}^n$ at deterministic times $0\le t_0\le\cdots\le t_n=T$.
- Measurability of $\sup_{0\le t\le T}M_t^2$ and its equality to $\sup_{t\in D}M_t^2$ for any countable dense subset $D$ of $[0,T]$ containing $T$.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Chapter 1, Section 3.
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer, 2016, Chapter 3.
