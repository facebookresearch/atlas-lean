# Point evaluation of the Gaussian heat potential

Fix an integer $d\ge 1$ and bounds $0<\lambda\le\Lambda$. Let $C$ be a real symmetric $d\times d$ matrix with eigenvalues in $[\lambda,\Lambda]$. For $r>0$ write the Gaussian density with mean $x\in\mathbb R^d$ and covariance $rC$ in terms of the heat kernel $\Phi$ as

$$
p_C(r,x,y)=(\det C)^{-1/2}\Phi\bigl(r/2,C^{-1/2}(y-x)\bigr).
$$

For $0\le s<T<\infty$ put $Q_{s,T}=[s,T]\times\mathbb R^d$ with Lebesgue measure. For smooth real $f$ compactly supported in its interior, define the backward heat potential by

$$
G_C f(u,x)=\int_u^T\int_{\mathbb R^d}p_C(t-u,x,y)f(t,y)\,dy\,dt,
\qquad s\le u\le T.
$$

The integral uses only times $t>u$. Fix $1<p<\infty$ and $q=p/(p-1)$. For each $u<T$ in this interval and every $x$, the functional $f\mapsto G_C f(u,x)$ extends continuously to $L^p(Q_{s,T})$ if and only if $p>(d+2)/2$. In that range the same integral converges absolutely and its operator norm is

$$
B_p(C,T-u)=\left(\int_0^{T-u}\int_{\mathbb R^d}p_C(r,0,y)^q\,dy\,dr\right)^{1/q}.
$$

This norm is bounded uniformly in $u,x,C$ by a constant depending only on $d,p,\lambda,T-s$. At $u=T$ the functional is zero. In particular, an $L^2$ estimate alone does not control point evaluation for time-dependent data when $d\ge 2$.

## Depends on

- [Fundamental solution of the heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The heat kernel has total mass one](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/integral-heat-kernel.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-lp-interior.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)

## Expansion

It remains to check the Gaussian norm computation, including divergence at the threshold, and the identification of the integral with the unique bounded extension above it.

## Sources

The result is derived here. The following credit is retained for the setting and conventions.

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7: Remark 4.13 (pp. 67 to 68: the $L^p$ singular-integral bound and the perturbation range, which depends only on $d$ and on the smallest and largest eigenvalues of $C$) and Remark 4.14 (p. 68: uniqueness for zero-drift coefficients uniformly close to a constant positive definite matrix); and (<https://math.nyu.edu/~varadhan/processes/chapter5.pdf>) Section 4.4, Lemma 4.6 and the discussion after it (pp. 59 to 61).
