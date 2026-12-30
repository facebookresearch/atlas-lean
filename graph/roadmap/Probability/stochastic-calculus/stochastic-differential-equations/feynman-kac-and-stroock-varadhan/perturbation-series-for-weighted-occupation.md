# A perturbation series for weighted occupation integrals

Fix an integer $d\ge 1$ and bounds $0<\lambda\le\Lambda$. Set $p=d+2$. Take a constant symmetric $d\times d$ matrix $C$ with spectrum in $[\lambda,\Lambda]$ and a constant $\kappa>0$ in the uniform heat-potential Hessian bound. Suppose $a$ is a Borel field of symmetric positive semidefinite matrices on $[0,\infty)\times\mathbb R^d$ with $\|a(t,y)-C\|_{\mathrm{op}}\le\varepsilon$ everywhere in Euclidean operator norm, where $\varepsilon\ge0$ and $\rho=\varepsilon\kappa<1$.

Let $\mathbb P$ solve the Stroock–Varadhan martingale problem for $(0,a)$ from $(s,x)$, where $s\ge0$ and $x\in\mathbb R^d$. Let $s\le u<T<\infty$ and let $H$ be a bounded nonnegative random variable measurable with respect to $\mathcal B_u=\sigma(X_r:0\le r\le u)$ for the coordinate process $X$. On $Q_{u,T}=[u,T]\times\mathbb R^d$ define the operator $K$ on real $L^p$ by

$$
Kf(t,y)=\frac12\sum_{i,j=1}^d (a_{ij}(t,y)-C_{ij})\,\partial_{ij}G_C f(t,y),
$$

using the spatial derivatives of the backward heat potential with terminal time $T$. Write $K^0 f=f$ and $K^{n+1}f=K(K^n f)$. For every Borel representative $f\in L^p(Q_{u,T})$,

$$
\mathbb E_{\mathbb P}\left[H\int_u^T f(t,X_t)\,dt\right]
=\sum_{n=0}^{\infty}\mathbb E_{\mathbb P}\left[H\,G_C(K^n f)(u,X_u)\right].
$$

The series converges absolutely. For $u=s$ and $H=1$ the functional is therefore independent of the choice of solution.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Point evaluation of the Gaussian heat potential](point-evaluation-of-the-gaussian-heat-potential.md)
- [A uniform space Hessian bound for the Gaussian heat potential](space-hessian-bound-for-the-heat-potential.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [An occupation bound for a nearly constant diffusion matrix](occupation-bound-for-a-nearly-constant-diffusion.md)
- [Equivalence of weak SDE solutions and the Stroock–Varadhan martingale problem](equivalence-weak-sde-and-martingale-problem.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Duhamel formula for the forced heat equation on Euclidean space](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-equation-on-euclidean-space/duhamel-formula-for-the-forced-heat-equation.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)

## Expansion

It remains to check the identity for smooth tests with a weight measurable at time $u$, the extension to $L^p$ on the shorter interval and the geometric remainder bound, including $\rho=0$.

## Sources

The result is derived here. The following credit is retained for the setting and conventions.

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7: Remark 4.13 (pp. 67 to 68: the $L^p$ singular-integral bound and the perturbation range, which depends only on $d$ and on the smallest and largest eigenvalues of $C$) and Remark 4.14 (p. 68: uniqueness for zero-drift coefficients uniformly close to a constant positive definite matrix); and (<https://math.nyu.edu/~varadhan/processes/chapter5.pdf>) Section 4.4, Lemma 4.6 and the discussion after it (pp. 59 to 61).
