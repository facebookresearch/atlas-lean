# Soshnikov's central limit theorem for linear statistics of determinantal processes

Linear statistics of determinantal point processes are asymptotically Gaussian when their variance diverges, their sup norm grows subpolynomially and their mean absolute size grows at most polynomially in the variance.

**Theorem (Soshnikov).** For each $L\ge0$ let $\mathcal X_L$ be a determinantal point process on a locally compact Polish space $E$ with Hermitian, locally trace-class kernel $K_L$ satisfying $0\le\mathcal K_L\le I$, and let $f_L:E\to\mathbb R$ be bounded measurable functions with precompact support. Write $S_g=\sum_{x\in\mathcal X_L}g(x)$ and $\operatorname{Var}_L$, $\mathbb E_L$ for variance and expectation under $\mathcal X_L$. Suppose that

$$\operatorname{Var}_LS_{f_L}\to\infty,$$

that $\sup_x|f_L(x)|=o\bigl((\operatorname{Var}_LS_{f_L})^{\varepsilon}\bigr)$ for every $\varepsilon>0$, and that $\mathbb E_LS_{|f_L|}=O\bigl((\operatorname{Var}_LS_{f_L})^{\delta}\bigr)$ for some $\delta>0$. Then

$$\frac{S_{f_L}-\mathbb E_LS_{f_L}}{\sqrt{\operatorname{Var}_LS_{f_L}}}\xrightarrow{d}\mathcal N(0,1).$$

## Expansion


Write the cumulants as signed sums of kernel-cycle integrals, or equivalently traces, using Soshnikov's diagonal trace convention (§1, equations (3)–(3′); §2, Lemma 1, equation (14)). Put $V_L=\operatorname{Var}_L S_{f_L}$. For each fixed integer $n>\max\{2,2\delta\}$, Lemma 2 bounds the normalized $n$th cumulant by $O(V_L^{\delta+\varepsilon-n/2})$, which tends to zero for $0<\varepsilon<n/2-\delta$ (§2, Lemma 2 and the normalization in equation (19), pp. 178–180). The appendix criterion then yields Gaussian convergence without requiring the estimate to control the lower orders (Appendix, Lemma 3, p. 185). The derivation of the cycle formula and the appendix argument using Marcinkiewicz's theorem and convergence of moments remain to be expanded.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](../determinantal-spectral-processes/fredholm-determinant-gap-probability.md)
- [Cycle formula for cumulants of determinantal linear statistics](determinantal-linear-statistic-cumulant-cycle-formula.md)
- [Cumulant growth bound for determinantal linear statistics](determinantal-linear-statistic-cumulant-growth-bound.md)
- [Gaussian convergence from vanishing high-order cumulants](gaussian-convergence-from-vanishing-high-order-cumulants.md)

## Sources

- A. Soshnikov, Gaussian limit for determinantal random point fields, Annals of Probability 30 (2002), 171-187, Theorem 1, <https://doi.org/10.1214/aop/1020107764>.
