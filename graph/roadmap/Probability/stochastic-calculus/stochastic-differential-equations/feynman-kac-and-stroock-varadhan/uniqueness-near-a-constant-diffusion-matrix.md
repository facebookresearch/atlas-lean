# Uniqueness for diffusion matrices uniformly close to a constant positive definite matrix

Fix $d \ge 1$ and use the notation of the [Stroock–Varadhan martingale problem](stroock-varadhan-diffusion-martingale-problem.md). For all $0 < \lambda \le \Lambda$ there is $\varepsilon = \varepsilon(d, \lambda, \Lambda) > 0$ with the following property. Let $C$ be a constant symmetric $d \times d$ matrix whose eigenvalues lie in $[\lambda, \Lambda]$, and let $a : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ be Borel measurable with

$$
\|a(t, y) - C\| \le \varepsilon \qquad \text{for all } (t, y) \in [0, \infty) \times \mathbb R^d .
$$

Then for every $(s, x) \in [0, \infty) \times \mathbb R^d$ the martingale problem for $(0, a)$, that is with zero drift, starting at $(s, x)$ has at most one solution. The size $\varepsilon$ depends only on $d$, $\lambda$ and $\Lambda$.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Expansion

This node is still high-level. A good expansion adds planned pages for:

- **An $L^p$ bound for the heat potential.** For the Gaussian kernel with covariance $C$, the second space derivatives of $f \mapsto \int_s^T \int_{\mathbb R^d} f(t, y)\, p_C(t - s, x, y)\, dy\, dt$ are bounded operators on $L^p([0, T] \times \mathbb R^d)$, with norm $\kappa(p, d, \lambda, \Lambda)$, for some $p = p(d)$ large enough (a singular-integral estimate of Calderón–Zygmund type). An $L^2$ bound does not suffice for $d \ge 2$ in the time-dependent case.
- **A priori estimate.** For any solution $\mathbb P$ of the martingale problem for $(0, a)$ with $\|a - C\| \le \varepsilon$, the functional $f \mapsto \mathbb E_{\mathbb P} \int_s^T f(t, X_t)\, dt$ is bounded on $L^p([s, T] \times \mathbb R^d)$, by the perturbation series with ratio $\varepsilon\, \kappa < 1$.
- **Uniqueness.** These functionals, hence the one-dimensional marginals of $\mathbb P$, do not depend on the solution; the Markov principle of the source (Section 4.4, Lemma 4.6) then identifies the whole law.

## Sources

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7: Remark 4.13 (pp. 67 to 68: the $L^p$ singular-integral bound and the perturbation range, which depends only on $d$ and on the smallest and largest eigenvalues of $C$) and Remark 4.14 (p. 68: uniqueness for zero-drift coefficients uniformly close to a constant positive definite matrix); and (<https://math.nyu.edu/~varadhan/processes/chapter5.pdf>) Section 4.4, Lemma 4.6 and the discussion after it (pp. 59 to 61).
