# Bahadur's bound on exact slopes

The exact Bahadur slope of a test, the almost-sure exponential rate at which its attained significance level decays under a fixed alternative, can never exceed twice the Kullback–Leibler distance from the alternative to the null.

**Theorem (Bahadur's bound).** Let $X_1, X_2, \dots$ be i.i.d. from $P_\vartheta$, $\vartheta \in \Theta$, let $\Theta_0 \subset \Theta$ be a nonempty null set, and let $T_n = T_n(X_1, \dots, X_n)$ be real test statistics, large values rejecting. Let $G_n(t) = \sup_{\vartheta_0 \in \Theta_0} P_{\vartheta_0}(T_n \ge t)$ and assume the attained level $L_n = G_n(T_n)$ is measurable. For $\theta \notin \Theta_0$ suppose

$$
-\frac{2}{n} \log L_n \to c(\theta) \quad P_\theta\text{-almost surely}
$$

(the exact slope). With $K(\theta, \vartheta_0) = \int \log(dP_\theta/dP_{\vartheta_0})\, dP_\theta$ if $P_\theta \ll P_{\vartheta_0}$ and $K(\theta, \vartheta_0) = +\infty$ otherwise,

$$
c(\theta) \le 2 \inf_{\vartheta_0 \in \Theta_0} K(\theta, \vartheta_0).
$$

## Expansion

Fix $\vartheta_0 \in \Theta_0$ with $K = K(\theta, \vartheta_0) < \infty$ (otherwise there is nothing to prove) and $\varepsilon > 0$. The attained level is a valid p-value: $P_{\vartheta_0}(L_n \le u) \le u$ for $u \in [0, 1]$. On the event $A_n = \{L_n \le e^{-n(K + 2\varepsilon)}\} \cap \{\tfrac1n \log \tfrac{dP^n_\theta}{dP^n_{\vartheta_0}} \le K + \varepsilon\}$ a change of measure gives $P_\theta(A_n) \le e^{n(K + \varepsilon)} P_{\vartheta_0}(L_n \le e^{-n(K+2\varepsilon)}) \le e^{-n\varepsilon}$, which is summable; with the strong law of large numbers for the log-likelihood ratio and Borel–Cantelli, $L_n > e^{-n(K + 2\varepsilon)}$ eventually $P_\theta$-almost surely, hence $c(\theta) \le 2(K + 2\varepsilon)$.

## Depends on

None.

## Proof depends on

- [Lln ae and L1](../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md)

## Sources

- R. R. Bahadur, "Rates of convergence of estimates and test statistics", *The Annals of Mathematical Statistics*, 1967, Theorems 1 and 2, <https://doi.org/10.1214/aoms/1177698949>.
- R. R. Bahadur, "Some Limit Theorems in Statistics", *SIAM*, 1971, Chapter 7, <https://doi.org/10.1137/1.9781611970630>.
