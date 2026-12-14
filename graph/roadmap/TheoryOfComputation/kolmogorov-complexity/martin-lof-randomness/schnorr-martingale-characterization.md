# Schnorr's martingale characterization of Martin-Löf randomness

An infinite binary sequence is Martin-Löf random exactly when no computably enumerable martingale, a betting strategy whose capital is approximable from below, wins unbounded capital on it.

**Theorem (Schnorr, 1971).** Let $\mu$ be the uniform (fair-coin) measure on Cantor space $2^{\mathbb{N}}$, write $X \upharpoonright n$ for the first $n$ bits of $X \in 2^{\mathbb{N}}$, and call $X$ *Martin-Löf random* if $X \notin \bigcap_m [U_m]$ for every Martin-Löf test $(U_m)$, where $[U]$ is the set of sequences with a prefix in $U$. A *martingale* is a function $d : 2^{<\mathbb{N}} \to [0, \infty)$ with $d(\sigma) = \tfrac{1}{2}(d(\sigma 0) + d(\sigma 1))$ for all $\sigma$; it is *c.e.* (left-c.e.) if the set $\{(\sigma, q) \in 2^{<\mathbb{N}} \times \mathbb{Q} : q < d(\sigma)\}$ is computably enumerable; and it *succeeds* on $X$ if $\limsup_n d(X \upharpoonright n) = \infty$. Then $X$ is Martin-Löf random if and only if no c.e. martingale succeeds on $X$.

## Expansion

Suppose a c.e. martingale $d$ succeeds on $X$. If $d(\emptyset) = 0$, the averaging condition and $d \ge 0$ force $d(\sigma) \le 2^{|\sigma|} d(\emptyset) = 0$ for all $\sigma$, so $d$ succeeds nowhere; hence $d(\emptyset) \gt 0$. The value $d(\emptyset)$ is only left-c.e., so comparisons with it are not effective; instead fix an integer $B \ge d(\emptyset)$ (a single constant for the given martingale, chosen non-uniformly) and let $U_m = \{\sigma : d(\sigma) \gt 2^m B\}$. Since $\{(\sigma, q) : q \lt d(\sigma)\}$ is c.e. and $2^m B$ is a rational computable from $m$, the sets $U_m$ are uniformly c.e. By Kolmogorov's (Ville's) inequality $\mu(\{Y : \sup_n d(Y\upharpoonright n) \gt c\}) \le d(\emptyset)/c$ for $c \gt 0$, so $\mu([U_m]) \le d(\emptyset)/(2^m B) \le 2^{-m}$, and $(U_m)$ is a Martin-Löf test. Because $\limsup_n d(X \upharpoonright n) = \infty$, $X$ has a prefix in every $U_m$, so $X$ is not Martin-Löf random. Conversely, from a Martin-Löf test $(U_m)$ define $d = \sum_m d_m$, where $d_m(\sigma) = 2^{|\sigma|}\,\mu([U_m] \cap [\sigma])$; each $d_m$ is a c.e. martingale with $d_m(\emptyset) \le 2^{-m}$ and $d_m(\sigma) = 1$ once $\sigma$ has a prefix in $U_m$, so $d$ is a c.e. martingale with $d(\emptyset) \le 2$ and finite values $d(\sigma) \le 2^{|\sigma|+1}$, and along any $X \in \bigcap_m [U_m]$ its capital exceeds every finite bound, so it succeeds on $X$.

Key unstated prerequisites needed before this node is ready for formalization:

- Martingales on Cantor space and Kolmogorov's (Ville's) inequality
- Left-c.e. real-valued functions
- Conversion between Martin-Löf tests and c.e. martingales

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)

## Sources

- C. P. Schnorr, "A unified approach to the definition of random sequences", *Mathematical Systems Theory* 5 (1971), 246–258, [https://doi.org/10.1007/BF01694181](https://doi.org/10.1007/BF01694181) (characterization by constructive martingales).
