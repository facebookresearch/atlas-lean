# Local Lipschitz continuity of the CLF–CBF quadratic program

For a reciprocal control barrier function with the relative-degree-one condition $L_g B \ne 0$ on the interior of the safe set, the minimizer of the CLF–CBF quadratic program is locally Lipschitz there, so the closed loop has unique local solutions.

## Statement

Let $D \subseteq \mathbb{R}^n$ be open, let $f : D \to \mathbb{R}^n$ and $g : D \to \mathbb{R}^{n \times m}$ define $\dot x = f(x) + g(x) u$ with $u \in \mathbb{R}^m$, and let $C = \{x \in D : h(x) \ge 0\}$ for a continuously differentiable $h : D \to \mathbb{R}$. Let $B : \operatorname{Int}(C) \to \mathbb{R}$ be a **reciprocal control barrier function** for $C$: $B$ is continuously differentiable and there are class-$\mathcal{K}$ functions $\alpha_1, \alpha_2, \alpha_3$ with $\frac{1}{\alpha_1(h(x))} \le B(x) \le \frac{1}{\alpha_2(h(x))}$ and $\inf_{u} [L_f B(x) + L_g B(x) u - \alpha_3(h(x))] \le 0$ for all $x \in \operatorname{Int}(C)$. Let $V$ be an exponentially stabilizing [control Lyapunov function](control-lyapunov-function-for-control-affine-systems.md), let $c_3 > 0$, let $\alpha$ be a class-$\mathcal{K}$ function, and let $H(x) \in \mathbb{R}^{(m+1) \times (m+1)}$ be positive definite and $F(x) \in \mathbb{R}^{m+1}$. Let $u^\ast(x)$ be the minimizer over $\bar u = (u, \delta) \in \mathbb{R}^m \times \mathbb{R}$ of $\frac{1}{2} \bar u^\top H(x) \bar u + F(x)^\top \bar u$ subject to

$$
L_f V(x) + L_g V(x) u + c_3 V(x) - \delta \le 0, \qquad L_f B(x) + L_g B(x) u - \alpha(h(x)) \le 0.
$$

Suppose that $f$, $g$, the gradients of $B$ and $V$, and $H$ and $F$ are locally Lipschitz, and that $L_g B(x) \ne 0$ for all $x \in \operatorname{Int}(C)$. Then $u^\ast(x)$ is locally Lipschitz continuous on $\operatorname{Int}(C)$, and it has a closed-form expression.

## Depends on

- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions for convex optimization](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Sources

- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), Theorem 3 and Definition 4, with constraints (33)–(34); numbering of the authors' revised manuscript, arXiv:1609.06408.
- A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control Barrier Functions: Theory and Applications*, Proceedings of the 18th European Control Conference (ECC), 2019, 3420–3431, [doi:10.23919/ecc.2019.8796030](https://doi.org/10.23919/ecc.2019.8796030), CLF–CBF–QP controllers.
