# Averaged extragradient iterates converge at rate O(1/T)

Let $E$ be a real normed space, $Z \subseteq E$, and $\omega$ a distance-generating function with derivative selection $\omega'$ and [Bregman divergence](../../../../Analysis/convex-analysis-and-variations/mirror-descent/bregman.md) $V_x(u) = \omega(u) - \omega(x) - \omega'(x)(u - x)$, strongly convex on $Z$ in the form $V_x(u) \ge \tfrac{\alpha}{2}\lVert u - x\rVert^2$ for some $\alpha > 0$. Let $F$ map $E$ to its dual, monotone on $Z$, $(F(a) - F(b))(a - b) \ge 0$, and $L$-Lipschitz there, $\lVert F(a) - F(b)\rVert_* \le L\lVert a - b\rVert$, with $L > 0$. For the mirror-prox (extragradient) method with step $\gamma = \alpha/(\sqrt2\,L)$, let $z_t, w_t \in Z$ satisfy, for every $t$, the first-order conditions of the prox steps $w_t = \operatorname{argmin}_{u \in Z}\{\gamma F(z_t)(u) + V_{z_t}(u)\}$ and $z_{t+1} = \operatorname{argmin}_{u \in Z}\{\gamma F(w_t)(u) + V_{z_t}(u)\}$: for all $u \in Z$,

$$
(\gamma F(z_t) - \omega'(z_t) + \omega'(w_t))(u - w_t) \ge 0, \qquad (\gamma F(w_t) - \omega'(z_t) + \omega'(z_{t+1}))(u - z_{t+1}) \ge 0.
$$

If $V_{z_0}(u) \le \Theta$ for all $u \in Z$, then for $N \ge 1$ the average $\bar w_N = \frac1N \sum_{t<N} w_t$ satisfies, for every $u \in Z$,

$$
F(u)(\bar w_N - u) \le \frac{\sqrt2\, \Theta L}{\alpha N}.
$$

## Related topics

- [The $O(1/N)$ saddle-point accuracy of mirror-prox with the step $\alpha / (\sqrt{2} L)$](../../../../Analysis/convex-analysis-and-variations/mirror-prox-method/mirror-prox-saddle-le-sqrt-two.md): for a convex-concave function $f$ and $F = (\partial_x f, -\partial_y f)$, the same bound controls the saddle-point gap of the averaged leading points.

## Sources

- A. Nemirovski, "Prox-Method with Rate of Convergence O(1/t) for Variational Inequalities with Lipschitz Continuous Monotone Operators and Smooth Convex-Concave Saddle Point Problems", SIAM Journal on Optimization 15(1) (2004); author PDF at <https://www2.isye.gatech.edu/~nemirovs/SIOPT_042562-1.pdf>, Section 3, Theorem 3.2, efficiency estimate (3.9), with the step (3.2) and $\Theta = \Theta(z_0)$ of (2.13); the saddle-point form is (3.10).
