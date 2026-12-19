# Converse sum-of-squares Lyapunov theorem

**Theorem (Parrilo and Jadbabaie, cited by Ahmadi and Jungers, §1, p. 3, reference 33).** Let $A_1,\ldots,A_m$ be real $n\times n$ matrices, with $m,n\ge 1$. Suppose the trajectory $x_{k+1}=A_{\sigma(k)}x_k$ tends to zero for every initial state $x_0\in\mathbb{R}^n$ and every sequence $\sigma(0),\sigma(1),\ldots$ of indices in $\{1,\ldots,m\}$. Then there exists a real homogeneous polynomial $p$ on $\mathbb{R}^n$ of positive even degree such that $p$ and each polynomial $x\mapsto p(x)-p(A_i x)$, for $1\le i\le m$, are strictly positive at every nonzero $x$ and are each a finite sum of squares of real polynomials.

## Depends on

- [Absolute asymptotic stability under arbitrary switching](absolute-asymptotic-stability-under-switching.md)

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §1, p. 2, equation (1) and the following definition of absolute asymptotic stability; §1, p. 3, the paragraph on sum-of-squares Lyapunov functions, footnotes 2–3, and reference 33.
