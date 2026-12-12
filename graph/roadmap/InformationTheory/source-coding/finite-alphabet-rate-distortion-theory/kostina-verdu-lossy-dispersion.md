# Kostina–Verdú fixed-length lossy compression dispersion

For stationary memoryless sources, the minimal rate of n-blocklength lossy codes meeting distortion d with excess-distortion probability epsilon is the rate-distortion function plus a Gaussian term governed by the variance of the d-tilted information.

**Theorem (Kostina–Verdú, 2012).** Let $X_1, X_2, \ldots$ be i.i.d. on a finite alphabet $\mathcal{X}$ with law $P_X$, let $\hat{\mathcal{X}}$ be finite and $d : \mathcal{X} \times \hat{\mathcal{X}} \to [0, \infty)$, with separable block distortion $d(x^n, \hat x^n) = \frac1n\sum_i d(x_i, \hat x_i)$. Let $d_{\min} = E[\min_{\hat x} d(X, \hat x)]$ and $d_{\max} = \min_{\hat x} E[d(X, \hat x)]$, so that the rate-distortion function $R(d)$ (in bits) is finite for $d \ge d_{\min}$ and positive exactly for $d < d_{\max}$. Fix $d$ with $d_{\min} < d < d_{\max}$ such that $R$ is differentiable at $d$, let $\lambda^* = -R'(d) > 0$, let $P_{\hat X^*}$ be a reproduction law attaining $R(d)$, and define the $d$-tilted information

$$
\jmath_X(x, d) = -\log_2 E\bigl[\exp_2\bigl(\lambda^* d - \lambda^* d(x, \hat X^*)\bigr)\bigr], \qquad \hat X^* \sim P_{\hat X^*},
$$

where $\exp_2(t) = 2^t$, and $V(d) = \operatorname{Var}[\jmath_X(X, d)]$. Fix $0 < \varepsilon < 1$, let $Q(t) = \int_t^\infty \frac{1}{\sqrt{2\pi}} e^{-u^2/2}\, du$, and let $R(n, d, \varepsilon)$ be the minimal $\frac1n\log_2 M$ over codes with $M$ reproduction words and $P[d(X^n, \hat{X}^n) > d] \le \varepsilon$. If $V(d) > 0$, then

$$
R(n, d, \varepsilon) = R(d) + \sqrt{\frac{V(d)}{n}}\, Q^{-1}(\varepsilon) + O\!\left(\frac{\log n}{n}\right).
$$

## Expansion

The converse is a one-shot bound: for any source $X$ and any code with $M$ reproduction words whose excess-distortion probability is $\epsilon$,

$$
\epsilon \ge \sup_{\gamma \ge 0} \Bigl( P\bigl[\jmath_X(X, d) \ge \log_2 M + \gamma\bigr] - 2^{-\gamma} \Bigr).
$$

For the product source the $d$-tilted information of $X^n$ is the sum of the i.i.d. terms $\jmath_X(X_i, d)$, so choosing $\gamma = \tfrac12 \log_2 n$ and applying the Berry–Esseen theorem (which needs $V(d) > 0$ and the finite third moment available on finite alphabets) gives the Gaussian term. The achievability uses random coding with the optimal reproduction distribution and a lower bound on the probability that a random codeword falls in the distortion ball, again via Berry–Esseen, with the $O(\log n / n)$ remainder.

Key unstated prerequisites needed before this node is ready for formalization:

- The $d$-tilted information and its properties at points where $R$ is differentiable.
- The one-shot converse for lossy compression in terms of the $d$-tilted information.
- The Berry–Esseen theorem and lower bounds on the probability of a distortion ball under the optimal reproduction law.

## Depends on

- [Finite Rate Distortion](finite-rate-distortion.md)

## Proof depends on

- [Finite Rate Distortion](finite-rate-distortion.md)
- [Achievability of the rate-distortion function](../achievability-of-the-rate-distortion-function.md)
- [Converse for lossy source coding](../converse-for-lossy-source-coding.md)
- [Covering lemma](../covering-lemma.md)

## Sources

- V. Kostina and S. Verdú, "Fixed-length lossy compression in the finite blocklength regime", *IEEE Transactions on Information Theory* 58(6) (2012), 3309–3338, [doi:10.1109/TIT.2012.2186786](https://doi.org/10.1109/TIT.2012.2186786) (main Gaussian-approximation theorem).
