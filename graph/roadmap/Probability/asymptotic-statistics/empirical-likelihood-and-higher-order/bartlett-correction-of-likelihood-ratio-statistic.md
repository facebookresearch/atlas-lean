# Bartlett correction of the likelihood ratio statistic

Rescaling the likelihood ratio statistic by Lawley's correction factor $1 + b/n$ removes the $O(1/n)$ error in Wilks' chi-square approximation, leaving an error of order $n^{-2}$ under Edgeworth-expansion, differentiation and localization regularity.

**Theorem (Lawley; Barndorff-Nielsen–Hall).** Let $X_1, \dots, X_n$ be i.i.d. from a parametric family $\{P_\vartheta : \vartheta \in \Theta\}$, $\Theta \subseteq \mathbb{R}^k$ open, with true value $\theta_0$ a nonboundary point of a smooth null manifold $\Theta_0 \subset \Theta$ of codimension $q \ge 1$ (that is, $\theta_0$ has a neighbourhood in which $\Theta_0$ is a smooth submanifold without boundary). Assume the log-density is sufficiently smooth in $\vartheta$ near $\theta_0$, that the Fisher information is nonsingular, and that the vector of normalized log-likelihood derivatives up to the order needed has enough finite moments and satisfies Cramér's condition, so that its distribution admits a valid Edgeworth expansion with remainder $O(n^{-2})$. Assume also that the normalization $\int p_\vartheta = 1$ of the densities may be differentiated under the integral sign at $\theta_0$ up to the order needed, so that the log-likelihood derivatives satisfy the Bartlett identities, and that the remainder of the local expansion of the likelihood ratio statistic changes its distribution function by $O(n^{-2})$ only. Assume moreover the localization conditions of the cited regular-model theory: the model is identifiable, and the restricted and unrestricted maximum likelihood estimators exist, are unique and lie in a fixed neighbourhood $V$ of $\theta_0$ on which the local expansion holds, with probability $1 - o(n^{-2})$ (so competing likelihood maxima away from $\theta_0$ are excluded). Let $W_n$ be the likelihood ratio statistic for $H_0 : \vartheta \in \Theta_0$, which on that event equals the statistic computed from fits localized to $V$. Let $b = b(\theta_0)$ be Lawley's relative coefficient, given by his formula in terms of joint cumulants of log-likelihood derivatives: the coefficient of $1/n$ in the formal expansion of $\mathbb{E}_{\theta_0}W_n/q$ (no claim about the actual expectation of $W_n$ is made here). Then

$$
P_{\theta_0}\Bigl( \frac{W_n}{1 + b/n} \le x \Bigr) = P\bigl( \chi^2_q \le x \bigr) + O(n^{-2})
$$

uniformly for $x$ in compact subsets of $(0, \infty)$, whereas in general $P_{\theta_0}(W_n \le x) = P(\chi^2_q \le x) + O(n^{-1})$.

## Expansion

The node needs: the stochastic expansion of the signed-root vector $R = R_1 + n^{-1/2}R_2 + n^{-1}R_3 + O_P(n^{-3/2})$ of the likelihood ratio, with components polynomial in normalized log-likelihood derivatives; the Edgeworth expansion of the law of $R$ (transferred from that of the derivatives by the delta method for Edgeworth expansions); Lawley's computation of $\mathbb{E} W_n$ through joint cumulants; and the structural fact that the $O(n^{-1})$ term of the density of $W_n = \|R\|^2$ is proportional to a scale change of the $\chi^2_q$ density while the odd-order terms vanish by symmetry, so that dividing by the exact $1 + b/n$ removes all terms up to $O(n^{-2})$. Corrections with an estimated $b$ require separate analysis and are not part of this node.

## Depends on

- [Wilks' theorem (simple null)](../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-log-like.md)

## Proof depends on

- [Wilks' theorem (simple null)](../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-log-like.md)

## Sources

- D. N. Lawley, "A general method for approximating to the distribution of likelihood ratio criteria", *Biometrika*, 1956, Section 3, <https://doi.org/10.2307/2332908>.
- O. E. Barndorff-Nielsen and P. Hall, "On the level-error after Bartlett adjustment of the likelihood ratio statistic", *Biometrika*, 1988, Theorem, <https://doi.org/10.2307/2336188>.
