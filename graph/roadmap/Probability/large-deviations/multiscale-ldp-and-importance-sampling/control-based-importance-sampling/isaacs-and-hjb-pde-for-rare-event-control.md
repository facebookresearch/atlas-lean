# Isaacs and Hamilton–Jacobi–Bellman PDEs for rare-event importance sampling

Evaluating the exponential decay rate of the minimal second moment for adaptive importance sampling leads to a zero-sum differential game whose Isaacs PDE pairs directly with the Hamilton–Jacobi–Bellman PDE of the rare-event value function.

Let $Y_0, Y_1, \dots$ be i.i.d. $\mathbb{R}^d$-valued random vectors with distribution $\mu$ whose cumulant generating function $H(\alpha) := \log \int_{\mathbb{R}^d} e^{\langle \alpha, y \rangle}\,\mu(dy)$ is finite for every $\alpha \in \mathbb{R}^d$, let $L(\beta) := \sup_{\alpha \in \mathbb{R}^d} \{\langle \alpha, \beta \rangle - H(\alpha)\}$ be its Legendre transform, let $S_n := Y_0 + \dots + Y_{n-1}$, and let $F : \mathbb{R}^d \to \mathbb{R}$ be a terminal cost.

For adaptive exponential-tilt importance sampling of $\mathbb{E}[\exp\{-n F(S_n / n)\}]$, the limit $W(x, t)$ of the scaled negative logarithm of the minimal second moment formally satisfies the **Isaacs equation**

$$
0 = W_t + \sup_{\alpha \in \mathbb{R}^d} \inf_{\beta \in \mathbb{R}^d} \bigl[\langle W_x, \beta \rangle + L(\beta) + \langle \alpha, \beta \rangle - H(\alpha)\bigr] = W_t - 2 H(-W_x / 2), \qquad W(x, 1) = 2 F(x),
$$

with supremizing feedback tilt $\alpha^*(x, t) = -W_x(x, t)/2$, while the large-deviation value function

$$
U(x, t) := \inf_{\varphi} \left\{\int_t^1 L(\dot{\varphi}(s))\, ds + F(\varphi(1)) : \varphi \text{ absolutely continuous},\; \varphi(t) = x\right\}
$$

satisfies the **Hamilton–Jacobi–Bellman (HJB) equation**

$$
0 = U_t - H(-U_x), \qquad U(x, 1) = F(x).
$$

Hence $W = 2 U$ whenever either equation has a unique solution, yielding the optimal adaptive feedback control $\alpha^*(x, t) = -U_x(x, t)$.

## Depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Cramér's theorem in ℝᵈ](../../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Proof depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Cramér's theorem in ℝᵈ](../../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Sources

- P. Dupuis and H. Wang, *Importance sampling, large deviations, and differential games*, Stoch. Stoch. Rep. 76 (2004), 481–508, Section 3.1, Equations (3.1)–(3.6), [Taylor & Francis](https://doi.org/10.1080/10451120410001733845).
- P. Dupuis and H. Wang, *Subsolutions of an Isaacs equation and efficient schemes for importance sampling*, Math. Oper. Res. 32 (2007), 723–757, Section 2 and Section 3, [INFORMS](https://doi.org/10.1287/moor.1070.0266).
