# An occupation bound for a nearly constant diffusion matrix

Fix an integer $d\ge 1$, $p=d+2$, $0<\lambda\le\Lambda$ and a constant symmetric $d\times d$ matrix $C$ with spectrum in $[\lambda,\Lambda]$. Let $\kappa>0$ satisfy the uniform space Hessian bound for $G_C$. Suppose $a:[0,\infty)\times\mathbb R^d\to\mathcal S_+^d$ is Borel measurable, with values in the symmetric positive semidefinite matrices, and

$$
\|a(t,y)-C\|_{\mathrm{op}}\le\varepsilon\quad\text{for every }(t,y),
\qquad \varepsilon\ge0,\qquad \rho=\varepsilon\kappa<1.
$$

Here the operator norm is Euclidean. Let $\mathbb P$ solve the zero-drift Stroock–Varadhan martingale problem for $(0,a)$ from $(s,x)$, with $s\ge 0$, $x\in\mathbb R^d$ and coordinate process $X$. For every $s<T<\infty$ and every Borel representative $f$ of a real $L^p(Q_{s,T})$ function,

$$
\mathbb E_{\mathbb P}\int_s^T |f(t,X_t)|\,dt
\le \frac{B_p(C,T-s)}{1-\rho}\,\|f\|_{L^p(Q_{s,T})}.
$$

Here $Q_{s,T}=[s,T]\times\mathbb R^d$ and $B_p$ is the norm of heat-potential evaluation at the initial time. In particular the signed integral $f\mapsto\mathbb E_{\mathbb P}\int_s^T f(t,X_t)\,dt$ is a bounded linear functional of the equivalence class of $f$.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Point evaluation of the Gaussian heat potential](point-evaluation-of-the-gaussian-heat-potential.md)
- [A uniform space Hessian bound for the Gaussian heat potential](space-hessian-bound-for-the-heat-potential.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Equivalence of weak SDE solutions and the Stroock–Varadhan martingale problem](equivalence-weak-sde-and-martingale-problem.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Duhamel formula for the forced heat equation on Euclidean space](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-equation-on-euclidean-space/duhamel-formula-for-the-forced-heat-equation.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-lp-interior.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)

## Expansion

It remains to check the estimate for spatially smoothed occupation measures with a constant independent of the smoothing radius, then its transfer to the original measure for every Borel representative. The finiteness of the original functional's norm must be proved before using it in a contraction estimate.

## Sources

The result is derived here. The following credit is retained for the setting and conventions.

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7: Remark 4.13 (pp. 67 to 68: the $L^p$ singular-integral bound and the perturbation range, which depends only on $d$ and on the smallest and largest eigenvalues of $C$) and Remark 4.14 (p. 68: uniqueness for zero-drift coefficients uniformly close to a constant positive definite matrix); and (<https://math.nyu.edu/~varadhan/processes/chapter5.pdf>) Section 4.4, Lemma 4.6 and the discussion after it (pp. 59 to 61).
