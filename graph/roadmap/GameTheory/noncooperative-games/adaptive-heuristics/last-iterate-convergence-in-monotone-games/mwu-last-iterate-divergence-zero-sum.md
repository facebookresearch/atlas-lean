# Multiplicative weights diverge from interior equilibria in zero-sum games

Let $A, B$ be the payoff matrices of an $m \times n$ constant-sum game, $A_{ij} + B_{ij} = c$ for all $i, j$ (zero-sum when $c = 0$), with a fully mixed [Nash equilibrium](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md) $(x^\star, y^\star)$. From positive mixed strategies $x^0, y^0$, both players simultaneously run multiplicative [weights](../../../../ComputerScience/machine-learning/online-learning-and-boosting/hedge-algorithm/weights.md) with the same constant step size $\eta > 0$: the row player reweights strategy $i$ by $\exp(\eta (A y^t)_i)$ and the column player strategy $j$ by $\exp(\eta (B^{\mathsf T} x^t)_j)$, each normalizing its weights to sum to one. Then:

1. the divergence $\mathrm{KL}(x^\star \Vert x^t) + \mathrm{KL}(y^\star \Vert y^t)$ is non-decreasing in $t$;
2. if $(x^0, y^0)$ is not a Nash equilibrium, the smallest coordinate of $(x^t, y^t)$ tends to $0$, and $(x^t, y^t)$ does not converge to $(x^\star, y^\star)$: the last iterate does not converge to equilibrium.

Suppose moreover that $a \le A_{ij} \le b$ for all entries, with $a < b$, and put $d = b - a$. Then:

3. for each horizon $T$, the row player's play is [Hedge](../../../../ComputerScience/machine-learning/online-learning-and-boosting/hedge-algorithm/alg-loss.md) at rate $\eta d$ from $x^0$ on the normalized losses $r_i^t = (b - (A y^t)_i)/d$: its loss $\sum_{t<T} \sum_i x_i^t r_i^t$ exceeds the loss of any fixed row $i$ by at most $\log(1/x_i^0)/(\eta d) + \eta d T/8$; likewise for the column player on the losses $((A^{\mathsf T} x^t)_j - a)/d$, with $\log(1/y_j^0)$;
4. for $T \ge 1$ the averages $(\bar x, \bar y)$ of the first $T$ profiles form an additive $\varepsilon_T$-Nash equilibrium, and their payoff $\bar x^{\mathsf T} A \bar y$ differs from the value $\sup_p \inf_q p^{\mathsf T} A q$ by at most $\varepsilon_T = \bigl(\log(1/\min_i x_i^0) + \log(1/\min_j y_j^0)\bigr)/(\eta T) + \eta d^2/4$, which tends to $\eta d^2/4$ as $T \to \infty$;
5. for uniform starts, the two logarithms are $\log m$ and $\log n$.

## Sources

- J. P. Bailey, G. Piliouras, "Multiplicative Weights Update in Zero-Sum Games", EC 2018, §3, Theorems 3.1 and 3.3 (the interior-equilibrium case), with $\eta = \log(1 + \epsilon)$; footnote 5 gives the order of the approximation. The explicit regret, tolerance and value bounds and the uniform-start case are derived here, with the Hoeffding bound of N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, §2.2, Theorem 2.2.
