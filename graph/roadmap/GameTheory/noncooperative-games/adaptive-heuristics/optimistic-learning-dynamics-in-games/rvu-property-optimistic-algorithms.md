# Regret bounded by variation in utilities for optimistic algorithms

An online learning algorithm with fixed parameters (for instance a fixed step size $\eta$) on the simplex of mixed strategies over $n$ actions satisfies the RVU property with parameters $\alpha > 0$ and $0 < \beta \le \gamma$ if against every loss sequence

$$
\mathrm{Reg}_T \le \alpha + \beta \sum_{t = 1}^T \lVert \ell^t - \ell^{t-1} \rVert_\infty^2 - \gamma \sum_{t = 1}^T \lVert x^t - x^{t-1} \rVert_1^2 .
$$

Optimistic follow-the-regularized-leader uses a fixed step size $\eta > 0$ and a regularizer $R$ that is $1$-strongly convex with respect to a norm $\lVert\cdot\rVert$. Assume every continuous linear perturbation of $R$ attains its minimum on the simplex. Let $x^0$ minimize $R$, let $\ell^0$ be the first prediction, and for $t \ge 1$ let $x^t$ minimize $\langle x, \sum_{s=1}^{t-1} \ell^s + \ell^{t-1}\rangle + R(x)/\eta$. The bound above holds with the dual norm $\lVert\cdot\rVert_*$ for loss differences and $\lVert\cdot\rVert$ for iterate differences, and with $\alpha = (\max R - \min R)/\eta$, $\beta = \eta$ and $\gamma = 1/(4\eta)$. Optimistic Hedge uses $R(x) = \sum_a x(a)\log x(a)$, with $0\log 0 = 0$. This regularizer is $1$-strongly convex in $\ell_1$ and gives $\alpha = (\log n)/\eta$.

For $n \ge 2$, strong convexity makes $R$ nonconstant, so the displayed $\alpha$ is positive. The displayed coefficients satisfy $\beta \le \gamma$ exactly when $0 < \eta \le 1/2$. Thus the RVU inequality holds with these coefficients for those step sizes, using the corresponding dual norms. For one action the displayed $\alpha$ is zero; any positive $\alpha$ works instead, since regret and iterate movement are zero. Unlike Definition 3 of Syrgkanis et al., the property here asks for the inequality only: a fixed-step algorithm need not have $o(T)$ regret against every loss sequence.

## Proof sketch

For the general bound, use comparison iterates $g^t$ that minimize the regularized cumulative loss through round $t$, without a prediction. The be-the-leader argument pairs the prediction error with $x^t-g^t$. Duality and strong convexity bound that term by $\eta\lVert\ell^t-\ell^{t-1}\rVert_*^2$; the remaining negative terms control consecutive play through the triangle inequality via $g^{t-1}$. A fixed step size does not give vanishing regret: for two actions with alternating losses $(1, 0), (0, 1), (1, 0), \dots$ and $\ell^0 = 0$, optimistic Hedge puts weight $1/(1 + e^{-\eta})$ on the losing action at every odd round after the first and weight $1/(1 + e^{-2\eta})$ at every even round, so its expected loss exceeds the loss of either fixed action, $\lceil T/2 \rceil$ or $\lfloor T/2 \rfloor$, by at least a positive constant times $T$ minus a constant. For $n \ge 2$, $T \ge 1$, $\ell^0 = 0$ and losses in $[0,1]^n$, dropping the negative term and choosing $\eta = \min\{1/2, \sqrt{(\log n)/T}\}$ when $T$ is known gives regret $O(\sqrt{T\log n} + \log n)$ from the same inequality.

## Depends on

- [Optimistic Hedge in a repeated normal-form game](optimistic-hedge-in-games.md)

## Proof depends on

- [The entropy is 1-strongly convex on the closed simplex, in convex-combination form](../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/mirror-descent/strong-convex-on-entropy.md)

## Sources

- V. Syrgkanis, A. Agarwal, H. Luo, R. E. Schapire, "Fast Convergence of Regularized Learning in Games", NeurIPS 2015, arXiv:1507.00407, Definition 3 and Proposition 7.
- A. Rakhlin, K. Sridharan, "Optimization, Learning, and Games with Predictable Sequences", NeurIPS 2013, arXiv:1311.1869.
