# Chernoff's likelihood ratio theorem for boundary and cone hypotheses

When the true parameter lies on the boundary of the null or alternative, the likelihood ratio statistic converges to the difference of squared distances from a Gaussian vector to the tangent cones of the hypotheses, a law that need not be chi-square.

**Theorem (Chernoff).** Let $X_1, \dots, X_n$ be i.i.d. from $P_\vartheta$, $\vartheta \in \Theta \subseteq \mathbb{R}^k$, and let $\theta_0 \in \Theta_0 \cap \Theta_1$, where $\Theta_0$ and $\Theta_0 \cup \Theta_1$ are approximated at $\theta_0$ by closed cones $C_0 \subseteq C$ in the sense that the rescaled sets $\sqrt n(\Theta_0 - \theta_0)$ and $\sqrt n(\Theta_0 \cup \Theta_1 - \theta_0)$ converge to $C_0$ and $C$ in the Painlevé–Kuratowski sense. Assume: (i) local asymptotic normality holds uniformly on compacts, i.e. for every compact $K$, $\sup_{h \in K}\bigl| \ell_n(\theta_0 + h/\sqrt n) - \ell_n(\theta_0) - h^\top\Delta_n + \tfrac12 h^\top I h \bigr| \to 0$ in $P_{\theta_0}$-probability, with $\Delta_n \rightsquigarrow N_k(0, I)$ and $I$ nonsingular; (ii) the maximum likelihood estimators restricted to $\Theta_0$ and to $\Theta_0 \cup \Theta_1$ are $\sqrt n$-consistent. Let $\Lambda_n = 2\bigl(\sup_{\Theta_0 \cup \Theta_1} \ell_n - \sup_{\Theta_0} \ell_n\bigr)$. Then under $P_{\theta_0}$, with $Z \sim N_k(0, I^{-1})$ and $\|v\|_I^2 = v^\top I v$,

$$
\Lambda_n \rightsquigarrow \inf_{c \in C_0} \|Z - c\|_I^2 - \inf_{c \in C} \|Z - c\|_I^2 .
$$

If $C_0$ and $C$ are linear subspaces the limit is $\chi^2_{\dim C - \dim C_0}$; for $\Theta_0 = \{\theta_0\}$ and a half-line alternative in dimension one it is $\tfrac12\delta_0 + \tfrac12\chi^2_1$.

## Expansion

The node needs: the uniform local quadratic expansion (i), which together with $\sqrt n$-consistency (ii) reduces $\sup_{\Theta_j}\ell_n - \ell_n(\theta_0)$ to $\sup_{h \in \sqrt n(\Theta_j - \theta_0),\, \|h\| \le M}(h^\top\Delta_n - \tfrac12 h^\top I h)$ up to $o_P(1)$ for large $M$; Painlevé–Kuratowski convergence of the rescaled sets, which turns these suprema into $\tfrac12(\|I^{-1}\Delta_n\|_I^2 - \inf_{c \in C_j}\|I^{-1}\Delta_n - c\|_I^2)$ asymptotically; and continuity of $z \mapsto \inf_{c \in C}\|z - c\|_I^2$, so that the continuous mapping theorem gives the limit. Wilks' theorem (linear cones) and the one-dimensional boundary case are special cases.

## Depends on

- [Quadratic mean differentiability implies local asymptotic normality](../../statistical-estimation/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/qmd-implies-local-asymptotic-normality.md)

## Proof depends on

- [Quadratic mean differentiability implies local asymptotic normality](../../statistical-estimation/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/qmd-implies-local-asymptotic-normality.md)

## Sources

- H. Chernoff, "On the distribution of the likelihood ratio", *The Annals of Mathematical Statistics*, 1954, Theorem 1, <https://doi.org/10.1214/aoms/1177728725>.
- A. W. van der Vaart, "Asymptotic Statistics", *Cambridge University Press*, 1998, Section 16.3, <https://doi.org/10.1017/cbo9780511802256>.
