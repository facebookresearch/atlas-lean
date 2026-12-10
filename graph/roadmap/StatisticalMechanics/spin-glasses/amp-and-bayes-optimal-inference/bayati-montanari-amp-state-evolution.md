# Bayati–Montanari state evolution theorem for AMP

For any fixed number of iterations $t \ge 1$, the empirical joint distribution of the AMP iterates converges almost surely as $n \to \infty$ to a centered Gaussian law whose variance and covariance follow the exact deterministic state-evolution recursion.

Consider the symmetric AMP iteration $x^{t + 1} = W f_t(x^t) - b_t f_{t - 1}(x^{t - 1})$ with $W \sim \mathrm{GOE}(n)$, Lipschitz denoisers $f_t : \mathbb{R} \to \mathbb{R}$ ($t \ge 0$) whose weak derivatives $f_t'$ are continuous almost everywhere, and an initialization $x^0 \in \mathbb{R}^n$ independent of $W$ whose empirical distribution converges in Wasserstein-$2$ distance to a probability law $P_{X_0}$ with finite second moment $\tau_1^2 := \mathbb{E}[f_0(X_0)^2] > 0$ (and analogously for the asymmetric compressed-sensing AMP with $m / n \to \delta \in (0, \infty)$).

Define the *state-evolution variance recursion* $(\tau_t^2)_{t \ge 1}$ recursively by

$$
\tau_1^2 := \mathbb{E}\bigl[f_0(X_0)^2\bigr],
\qquad
\tau_{t + 1}^2 := \mathbb{E}\bigl[f_t(\tau_t Z)^2\bigr], \qquad Z \sim \mathcal{N}(0, 1)
$$

(with non-degenerate $\tau_t > 0$; for asymmetric AMP with noise $Z_{\mathrm{noise}}$ of variance $\sigma^2$, $\tau_{t+1}^2 = \sigma^2 + \frac{1}{\delta}\mathbb{E}[(\eta_t(X_0 + \tau_t Z) - X_0)^2]$). A test function $\psi : \mathbb{R}^2 \to \mathbb{R}$ is *pseudo-Lipschitz of order $2$* if $|\psi(x) - \psi(y)| \le L(1 + \|x\|_2 + \|y\|_2)\|x - y\|_2$ for some constant $L < \infty$.

**Theorem (Bayati–Montanari, 2011, Theorem 1; Berthier–Montanari–Nguyen, 2020, Theorem 1).** For every fixed iteration $t \ge 1$ and every order-$2$ pseudo-Lipschitz function $\psi : \mathbb{R}^2 \to \mathbb{R}$,

$$
\lim_{n \to \infty} \frac{1}{n} \sum_{i = 1}^{n} \psi\bigl(x_i^t,\, x_i^0\bigr) = \mathbb{E}\bigl[\psi(\tau_t Z,\, X_0)\bigr] \qquad \text{almost surely},
$$

where $Z \sim \mathcal{N}(0, 1)$ is independent of $X_0 \sim P_{X_0}$. More generally, for every fixed $t \ge 1$, the joint empirical law of $(x_i^1, \dots, x_i^t, x_i^0)_{i = 1}^n$ converges almost surely in Wasserstein-$2$ distance to the law of $(Z_1, \dots, Z_t, X_0)$, where $(Z_1, \dots, Z_t)$ is a centered Gaussian vector independent of $X_0$ with covariance $\mathbb{E}[Z_s Z_r] = \mathbb{E}[f_{s-1}(Z_{s-1}) f_{r-1}(Z_{r-1})]$ (taking $Z_0 = X_0$ in the symmetric case).

## Depends on

- [Approximate Message Passing (AMP) and the Onsager reaction term](approximate-message-passing-and-onsager-term.md): symmetric and asymmetric AMP iterations and Onsager coefficient $b_t$
- [Bolthausen's iterative Gaussian conditioning lemma](bolthausen-iterative-gaussian-conditioning.md): Bolthausen's iterative Gaussian conditioning decomposition

## Proof depends on

- [Bolthausen's iterative Gaussian conditioning lemma](bolthausen-iterative-gaussian-conditioning.md): inductive conditioning of $W$ on the previous $t$ iterates to isolate fresh Gaussian noise and Onsager cancellation
- [Stein's lemma](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md): Stein's lemma equating $\mathbb{E}[Z_{t-1} f_t(Z_t)]$ with $\mathbb{E}[f_t'(Z_t)] \operatorname{Cov}(Z_{t-1}, Z_t)$ to cancel $b_t f_{t-1}(x^{t-1})$
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): concentration of empirical inner products and Lipschitz averages

## Expansion

Break into: (1) inductive statement tracking five simultaneous empirical convergence properties at step $t$ (pseudo-Lipschitz law of $x^t$, inner products $\langle f_s(x^s), f_r(x^r)\rangle / n$, inner products $\langle x^s, f_r(x^r)\rangle / n$, Onsager coefficient convergence $b_t \to \mathbb{E}[f_t'(\tau_t Z)]$, and Gram-matrix invertibility of $Q_t$); (2) application of Bolthausen's conditioning lemma to $W f_t(x^t)$ given $(x^1, \dots, x^t)$; (3) exact cancellation of the Onsager term via Stein's lemma and the inductive empirical inner products; (4) strong law of large numbers for the fresh orthogonal Gaussian projection.

## Sources

- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, Theorem 1 and Lemma 1, [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
- R. Berthier, A. Montanari, and P.-M. Nguyen, "State evolution for approximate message passing with non-separable functions", *Information and Inference* 9 (2020), 33–79, Theorem 1, [doi:10.1093/imaiai/iay021](https://doi.org/10.1093/imaiai/iay021).
- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, "A Unifying Tutorial on Approximate Message Passing", *Foundations and Trends in Machine Learning* 15 (2022), 335–536, Theorem 2.1, [doi:10.1561/2200000092](https://doi.org/10.1561/2200000092).
