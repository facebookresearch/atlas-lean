# Continuity in the starting point of the Stroock–Varadhan solutions for continuous uniformly elliptic diffusions

Fix $d \ge 1$ and let $a$, $b$ and $\mathbb P_{s, x}$ be as in [Stroock–Varadhan well-posedness and strong Markov property for continuous uniformly elliptic diffusions](stroock-varadhan-well-posedness-elliptic-bounded-drift.md): $a : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ is bounded, continuous and uniformly positive definite, $b : [0, \infty) \times \mathbb R^d \to \mathbb R^d$ is bounded and Borel measurable, and $\mathbb P_{s, x}$ is the unique solution of the [martingale problem](stroock-varadhan-diffusion-martingale-problem.md) for $(b, a)$ starting at $(s, x)$. Then $(s, x) \mapsto \mathbb P_{s, x}$ is weakly continuous: if $(s_n, x_n) \to (s, x)$ in $[0, \infty) \times \mathbb R^d$, then $\int F \, d\mathbb P_{s_n, x_n} \to \int F \, d\mathbb P_{s, x}$ for every bounded continuous $F$ on $W_d = C([0, \infty), \mathbb R^d)$ with the topology of uniform convergence on compact time intervals.

## Depends on

- [Stroock–Varadhan well-posedness and strong Markov property for continuous uniformly elliptic diffusions](stroock-varadhan-well-posedness-elliptic-bounded-drift.md)
- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Existence for the Stroock–Varadhan martingale problem with bounded continuous coefficients](existence-for-continuous-coefficients-by-approximation.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Expansion

This node is still high-level. A good expansion adds planned pages for:

- **Tightness.** The laws $\mathbb P_{s_n, x_n}$ are tight on $W_d$: the modulus bound in the proof of the [approximation theorem](existence-for-continuous-coefficients-by-approximation.md) depends only on the bound of the coefficients, and each path is constant before its starting time.
- **Limit points.** Every weak limit point solves the martingale problem for $(b, a)$ starting at $(s, x)$. For continuous $b$ this is the passage to the limit in the approximation theorem; for bounded measurable $b$ the drift term is not a continuous function of the path, and the step needs a bound on $\mathbb E \int_s^T |b - b_k|(t, X_t)\, dt$, uniform over solutions, for continuous $b_k$ close to $b$ in a local $L^p$ norm (this uses the uniform ellipticity of $a$).
- **Identification.** Uniqueness from the well-posedness page identifies every limit point with $\mathbb P_{s, x}$.

## Sources

- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Classics in Mathematics, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28999-2), Chapter 7, Theorem 7.2.1 and Chapter 6, Theorem 6.2.2 (not read; unverified).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 5, Section 5.4, Theorem 5.4.28 (not read; unverified).
