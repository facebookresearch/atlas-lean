# Converse for lossy source coding

Let $X_1, X_2, \dots$ be independent with common distribution $P_X$ on a finite alphabet $\mathcal X$, let $\hat{\mathcal X}$ be a finite nonempty reconstruction alphabet with a distortion measure $d : \mathcal X \times \hat{\mathcal X} \to [0, \infty)$, and let

$$R(D) = \inf\{ I(X;\hat{X}) : P_{\hat{X}\mid X} \text{ with } \mathbb{E}\, d(X,\hat{X}) \le D \} \in [0, +\infty]$$

be the [rate-distortion function](finite-alphabet-rate-distortion-theory/finite-rate-distortion.md), the infimum over the reconstruction channels of the [mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md) in bits, with $\inf \emptyset = +\infty$, for every real $D$. Then:

1. $R$ is nonincreasing in $D$;
2. $R$ is convex: $R(ta + (1-t)b) \le t\,R(a) + (1-t)\,R(b)$ for all reals $a, b$ and $t \in [0, 1]$, in $[0, +\infty]$, infeasible budgets included;
3. every block code of blocklength $n \ge 1$ with $M \ge 1$ messages, given by a randomized encoder $\mathcal X^n \to \{1, \dots, M\}$ and a randomized decoder $\{1, \dots, M\} \to \hat{\mathcal X}^n$, whose expected per-letter distortion $\mathbb E\big[\frac1n\sum_{i=1}^n d(X_i, \hat X_i)\big]$ is at most $D$, has rate at least $R(D)$: $R(D) \le \frac{\log_2 M}{n}$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025 (author draft), Theorem 24.3 (general converse), Corollary 24.6, Theorem 24.7 and Theorem 24.8. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
