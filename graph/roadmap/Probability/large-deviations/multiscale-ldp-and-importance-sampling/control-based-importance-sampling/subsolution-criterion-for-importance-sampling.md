# Dupuis–Wang HJB subsolution criterion for importance sampling

Because exact solutions of the rare-event HJB PDE are rarely smooth or closed-form, Dupuis and Wang characterize efficient feedback sampling controls via classical or mollified subsolutions $\bar{U}$ of the HJB equation.

Let $\mathbb{H}(x, p) = b(x)\cdot p - \frac{1}{2}|\sigma(x)^\top p|^2$ be the HJB Hamiltonian for the small-noise diffusion $dX^\varepsilon_t = b(X^\varepsilon_t)\,dt + \sqrt{\varepsilon}\,\sigma(X^\varepsilon_t)\,dW_t$ with terminal cost $g : \mathbb{R}^d \to [0, \infty)$ on $[0, T]$. A function $\bar{U} \in C^{1,2}([0, T] \times \mathbb{R}^d)$ with bounded derivatives is a **classical subsolution** of the HJB equation if

$$
\partial_t \bar{U}(t, x) + \mathbb{H}\bigl(x, \nabla_x \bar{U}(t, x)\bigr) \ge 0 \qquad \text{for all } (t, x) \in [0, T) \times \mathbb{R}^d,
$$

and

$$
\bar{U}(T, x) \le g(x) \qquad \text{for all } x \in \mathbb{R}^d.
$$

Associated with any subsolution $\bar{U}$ is the **state-dependent feedback importance sampling control**

$$
\bar{v}(t, x) := -\sigma(x)^\top \nabla_x \bar{U}(t, x).
$$

Whenever $\bar{U}_1, \dots, \bar{U}_k$ are subsolutions (for example, corresponding to competing rare-event pathways), their pointwise minimum $\min_j \bar{U}_j$ is a viscosity subsolution, and its smooth log-sum-exp mollification $\bar{U}_\delta(t, x) := -\delta \log\bigl(\sum_{j=1}^k e^{-\bar{U}_j(t, x)/\delta}\bigr)$ ($\delta > 0$) remains a classical subsolution because $\mathbb{H}(x, \cdot)$ is concave in $p$: since $\bar{U}_\delta \le \min_j \bar{U}_j$, the terminal inequality $\bar{U}_\delta(T, x) \le g(x)$ holds exactly, while the initial value obeys $\bar{U}_\delta(0, x_0) \ge \min_j \bar{U}_j(0, x_0) - \delta \log k$.

## Depends on

- [Isaacs and Hamilton–Jacobi–Bellman PDEs for rare-event importance sampling](isaacs-and-hjb-pde-for-rare-event-control.md)

## Proof depends on

- [Isaacs and Hamilton–Jacobi–Bellman PDEs for rare-event importance sampling](isaacs-and-hjb-pde-for-rare-event-control.md)

## Sources

- P. Dupuis and H. Wang, *Subsolutions of an Isaacs equation and efficient schemes for importance sampling*, Math. Oper. Res. 32 (2007), 723–757, Section 3.3, [INFORMS](https://doi.org/10.1287/moor.1070.0266).
- A. Budhiraja and P. Dupuis, *Analysis and Approximation of Rare Events: Representations and Weak Convergence Methods*, Probability Theory and Stochastic Modelling 94, Springer (2019), Chapter 14, Section 14.3, [Springer](https://doi.org/10.1007/978-1-4939-9579-0).
- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Section 2.3 (Definition 2.3, Condition 2.4, Equations (7)–(9)), [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
