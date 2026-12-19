# Soshnikov's central limit theorem for linear statistics of determinantal processes

Linear statistics of determinantal point processes are asymptotically Gaussian when their variance diverges, their sup norm grows subpolynomially and their mean absolute size grows at most polynomially in the variance.

**Theorem (Soshnikov).** For each $L\ge0$ let $\mathcal X_L$ be a determinantal point process on a locally compact Polish space $E$ with Hermitian, locally trace-class kernel $K_L$ satisfying $0\le\mathcal K_L\le I$, and let $f_L:E\to\mathbb R$ be bounded measurable functions with precompact support. Write $S_g=\sum_{x\in\mathcal X_L}g(x)$ and $\operatorname{Var}_L$, $\mathbb E_L$ for variance and expectation under $\mathcal X_L$. Suppose that

$$\operatorname{Var}_LS_{f_L}\to\infty,$$

that $\sup_x|f_L(x)|=o\bigl((\operatorname{Var}_LS_{f_L})^{\varepsilon}\bigr)$ for every $\varepsilon>0$, and that $\mathbb E_LS_{|f_L|}=O\bigl((\operatorname{Var}_LS_{f_L})^{\delta}\bigr)$ for some $\delta>0$. Then

$$\frac{S_{f_L}-\mathbb E_LS_{f_L}}{\sqrt{\operatorname{Var}_LS_{f_L}}}\xrightarrow{d}\mathcal N(0,1).$$

## Expansion

Express the cumulants of linear statistics as alternating sums of traces of products of the kernel operator and multiplication by f. Use Soshnikov's cumulant estimate, which bounds the k-th cumulant for k at least 3 by a constant depending on k times a power of the sup norm of f times quantities controlled by the variance and by the mean of the linear statistic of |f|. Under the three growth conditions these cumulants are of smaller order than the k/2 power of the variance, so the normalized statistic has cumulants converging to those of a standard Gaussian.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](../determinantal-spectral-processes/fredholm-determinant-gap-probability.md)

## Sources

- A. Soshnikov, Gaussian limit for determinantal random point fields, Annals of Probability 30 (2002), 171-187, Theorem 1, <https://doi.org/10.1214/aop/1020107764>.
