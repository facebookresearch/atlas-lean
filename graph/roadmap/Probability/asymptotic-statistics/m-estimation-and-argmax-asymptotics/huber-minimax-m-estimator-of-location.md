# Huber's minimax M-estimator of location

Among regular location M-estimators, the one with clipped linear score $\psi_k(x) = \max(-k, \min(k, x))$ minimizes the worst-case asymptotic variance over an atomless $\varepsilon$-contaminated normal neighbourhood.

**Theorem (Huber).** Fix $0 < \varepsilon < 1$ and let $\mathcal{P}_\varepsilon = \{G = (1-\varepsilon)\Phi + \varepsilon H\}$, where $\Phi$ is the standard normal distribution function and $H$ ranges over symmetric distributions on $\mathbb{R}$ without atoms. Call a score $\psi$ admissible if it is odd, nondecreasing, bounded and not identically zero and, for every $G \in \mathcal{P}_\varepsilon$, the function $\lambda_G(t) = \int \psi(x - t)\, dG(x)$ is differentiable at $t = 0$ with $\lambda_G'(0) < 0$. For such $\psi$ and i.i.d. observations $X_1,\dots,X_n$ with common distribution $G\in\mathcal P_\varepsilon$, the location M-estimator (a measurable root of $\sum_i \psi(X_i - T_n) = 0$) satisfies $\sqrt{n}\,T_n \rightsquigarrow N(0, V(\psi, G))$ under $G$, with

$$
V(\psi, G) = \frac{\int \psi^2 \, dG}{\lambda_G'(0)^2}.
$$

Let $k > 0$ solve $2\varphi(k)/k - 2\Phi(-k) = \varepsilon/(1 - \varepsilon)$, let $\psi_k(x) = \max(-k, \min(k, x))$ (admissible, with $\lambda_G'(0) = -G((-k, k))$), and let $G_0 \in \mathcal{P}_\varepsilon$ have density $(1-\varepsilon)\varphi(x)$ for $|x| \le k$ and $(1-\varepsilon)\varphi(k) e^{-k(|x| - k)}$ for $|x| > k$. Then

$$
\sup_{G \in \mathcal{P}_\varepsilon} V(\psi_k, G) = V(\psi_k, G_0) = \frac{1}{I(G_0)} = \inf_{\psi \text{ admissible}}\ \sup_{G \in \mathcal{P}_\varepsilon} V(\psi, G),
$$

where $I(G_0)$ is the Fisher information for location of $G_0$.

## Expansion

The node needs: asymptotic normality of location M-estimators with nondecreasing bounded scores via the population estimating function $\lambda_G$ (differentiability of $\lambda_G$ at $0$ replaces pointwise differentiability of $\psi$, which fails at the clipping points); the Cramér–Rao type bound $V(\psi, G_0) \ge 1/I(G_0)$ with equality for $\psi \propto -g_0'/g_0 = \psi_k$; the variational fact that $G_0$ minimizes $I$ over $\mathcal{P}_\varepsilon$; and the saddle-point inequality $V(\psi_k, G) \le V(\psi_k, G_0)$ for every $G$ in the neighbourhood, which holds because contamination mass placed outside $(-k, k)$ maximizes $\int\psi_k^2 dG$ and minimizes $G((-k,k))$. Atomless contamination guarantees that $\lambda_G$ is differentiable at $0$ for $\psi_k$.

## Depends on

- [Asymptotic normality of M-estimators under Lipschitz criteria](asymptotic-normality-of-m-estimators-under-lipschitz-criteria.md)

## Proof depends on

- [Asymptotic normality of M-estimators under Lipschitz criteria](asymptotic-normality-of-m-estimators-under-lipschitz-criteria.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Sources

- P. J. Huber, "Robust estimation of a location parameter", *The Annals of Mathematical Statistics*, 1964, Section 4, <https://doi.org/10.1214/aoms/1177703732>.
- P. J. Huber and E. M. Ronchetti, "Robust Statistics", *Wiley*, 2009, Section 4.5, <https://doi.org/10.1002/9780470434697>.
