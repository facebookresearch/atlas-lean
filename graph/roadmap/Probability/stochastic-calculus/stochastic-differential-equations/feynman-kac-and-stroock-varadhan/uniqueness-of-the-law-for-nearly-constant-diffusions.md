# Uniqueness for diffusion matrices uniformly close to a constant positive definite matrix

For every integer $d\ge1$ and all $0<\lambda\le\Lambda$ there exists $\varepsilon=\varepsilon(d,\lambda,\Lambda)>0$ with the following property. Let $C$ be a constant real symmetric $d\times d$ matrix with eigenvalues in $[\lambda,\Lambda]$. Let $a:[0,\infty)\times\mathbb R^d\to\mathcal S_+^d$ be Borel measurable with values in the symmetric positive semidefinite matrices. Suppose that in Euclidean operator norm

$$
\|a(t,y)-C\|_{\mathrm{op}}\le\varepsilon
\qquad\text{for every }(t,y)\in[0,\infty)\times\mathbb R^d.
$$

Then for every $(s,x)\in[0,\infty)\times\mathbb R^d$ the Stroock–Varadhan martingale problem for $(0,a)$ with zero drift starting at $(s,x)$ has at most one solution on $C([0,\infty),\mathbb R^d)$. No existence assertion is made.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [A uniform space Hessian bound for the Gaussian heat potential](space-hessian-bound-for-the-heat-potential.md)
- [A perturbation series for weighted occupation integrals](perturbation-series-for-weighted-occupation.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

It remains to verify the uniform choice of radius and the Markov principle for identifying the law. This includes recovering one-time marginals at every time from occupation integrals, testing them with weights depending on the past and passing from finite-dimensional distributions to the whole path law.

## Sources

The result is derived here. The following credit is retained for the setting and conventions.

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7: Remark 4.13 (pp. 67 to 68: the $L^p$ singular-integral bound and the perturbation range, which depends only on $d$ and on the smallest and largest eigenvalues of $C$) and Remark 4.14 (p. 68: uniqueness for zero-drift coefficients uniformly close to a constant positive definite matrix); and (<https://math.nyu.edu/~varadhan/processes/chapter5.pdf>) Section 4.4, Lemma 4.6 and the discussion after it (pp. 59 to 61).
