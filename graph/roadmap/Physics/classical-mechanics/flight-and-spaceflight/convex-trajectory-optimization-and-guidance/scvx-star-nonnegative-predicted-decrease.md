# Nonnegative predicted decrease in the SCvx* subproblem

**Lemma (Oguri, §IV-A, Lemma 3, nonnegativity part).** Let $n$ be the decision dimension, and let $m$ and $q$ be the numbers of equality and inequality residuals to be penalized. Let $C\subseteq\mathbb{R}^n$ be a convex constraint set, for example one defined by affine equalities and convex inequalities, and let $\bar z\in C$ be a reference point. Let $f_0:\mathbb{R}^n\to\mathbb{R}$ be the differentiable strictly convex objective. Let $g:\mathbb{R}^n\to\mathbb{R}^m$ and $h:\mathbb{R}^n\to\mathbb{R}^q$ be differentiable residual maps for the constraints $g(z)=0$ and $h(z)\le 0$ that are to be linearized and relaxed. For a weight $w>0$, equality multipliers $\lambda\in\mathbb{R}^m$, and inequality multipliers $\mu\in\mathbb{R}_{\ge 0}^q$, define the penalty for $a\in\mathbb{R}^m$ and $b\in\mathbb{R}^q$ by

$$
P(a,b)=\lambda^\top a+\frac{w}{2}\|a\|_2^2+\mu^\top [b]_{+} + \frac{w}{2}\|[b]_{+}\|_2^2,
$$

where $[b]_{+}$ takes the componentwise maximum with zero. Let $J(z)=f_0(z)+P(g(z),h(z))$. For $u=g,h$, let $\tilde u(z)=u(\bar z)+Du(\bar z)(z-\bar z)$, with $Du$ the derivative of $u$. The convex subproblem minimizes $L(z,\xi,\zeta)=f_0(z)+P(\xi,\zeta)$ over $z\in C$ with $\|z-\bar z\|_\infty\le r$ for a radius $r>0$ and slacks $\xi\in\mathbb{R}^m$, $\zeta\in\mathbb{R}^q$ subject to $\tilde g(z)=\xi$, $\tilde h(z)\le\zeta$, and $\zeta\ge 0$. If $(z_*,\xi_*,\zeta_*)$ solves the subproblem, then

$$
\Delta L:=J(\bar z)-L(z_*,\xi_*,\zeta_*)\ge 0.
$$

**Proof.** At $\bar z$ the linearized residuals agree with the original residuals. Thus $(\bar z,g(\bar z),[h(\bar z)]_+)$ is a feasible comparison point. Its model value is $J(\bar z)$, since taking the positive part twice leaves it unchanged. The subproblem minimum is no greater than this value. Both evaluations use the same $w,\lambda,\mu$ (Oguri, §III-C, Remark 1, and §IV-A, Eq. (19)).

## Depends on

- [Sequential convex programming for nonconvex trajectory optimization](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/direct-collocation-and-convex-trajectory-optimization/sequential-convex-programming-for-nonconvex-trajectory-optimization.md)

## Sources

- K. Oguri, *Successive convexification with feasibility guarantee via augmented Lagrangian for non-convex optimal control problems*, IEEE CDC (2023), 3296–3302, [doi:10.1109/CDC49753.2023.10383462](https://doi.org/10.1109/CDC49753.2023.10383462). [arXiv:2304.14564v3](https://arxiv.org/pdf/2304.14564v3), PDF pp. 3–4, §III-A, Eq. (4) and Problem 3; §III-B, Eqs. (6)–(7) and Problem 4; §III-C, Eq. (13b) and Remark 1; §IV-A, Lemma 3 and Eq. (19).
