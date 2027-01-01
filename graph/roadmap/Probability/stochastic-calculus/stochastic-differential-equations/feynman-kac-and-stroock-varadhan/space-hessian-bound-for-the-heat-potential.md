# A uniform space Hessian bound for the Gaussian heat potential

Fix an integer $d\ge 1$ and bounds $0<\lambda\le\Lambda$. Set $p=d+2$. There is a finite $\kappa=\kappa(p,d,\lambda,\Lambda)>0$ valid for every real symmetric $d\times d$ matrix $C$ with spectrum in $[\lambda,\Lambda]$ and every $0\le s<T<\infty$.

For the backward heat potential $G_C$ on $Q_{s,T}=[s,T]\times\mathbb R^d$, the spatial Hessian $D_x^2 G_C$ on smooth real functions compactly supported in the interior extends to a bounded linear operator on $L^p(Q_{s,T})$ with values in the matrix-valued $L^p$ space. For all $f$ in this domain,

$$
\frac{\sqrt d}{2}\,\bigl\|\,|D_x^2G_C f|_{\mathrm F}\,\bigr\|_{L^p(Q_{s,T})}
\le \kappa\,\|f\|_{L^p(Q_{s,T})},
\qquad |M|_{\mathrm F}^2=\sum_{i,j=1}^d M_{ij}^2.
$$

The extended derivatives are distributional derivatives in the interior. No constant in the bound depends on the time horizon.

## Depends on

- [Point evaluation of the Gaussian heat potential](point-evaluation-of-the-gaussian-heat-potential.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Duhamel formula for the forced heat equation on Euclidean space](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-equation-on-euclidean-space/duhamel-formula-for-the-forced-heat-equation.md)
- [Gaussian majorants for the derivatives of the heat kernel](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-equation-on-euclidean-space/gaussian-majorants-for-heat-kernel-derivatives.md)
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-lp-interior.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)

## Expansion

It remains to verify the parabolic Calderón–Zygmund estimate, including the uniform kernel bounds, cancellation on space-time boxes, the passage from weak type $(1,1)$ to the required exponent, and the restriction to a finite time interval.

## Sources

The result is derived here. The following credit is retained for the setting and conventions.

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7: Remark 4.13 (pp. 67 to 68: the $L^p$ singular-integral bound and the perturbation range, which depends only on $d$ and on the smallest and largest eigenvalues of $C$) and Remark 4.14 (p. 68: uniqueness for zero-drift coefficients uniformly close to a constant positive definite matrix); and (<https://math.nyu.edu/~varadhan/processes/chapter5.pdf>) Section 4.4, Lemma 4.6 and the discussion after it (pp. 59 to 61).
