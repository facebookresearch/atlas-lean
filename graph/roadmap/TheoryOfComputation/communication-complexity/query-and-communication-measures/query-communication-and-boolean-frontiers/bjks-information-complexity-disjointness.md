# BJKS information-complexity direct-sum lower bound for disjointness

Under the product-conditioned collapsing distribution for $\mathrm{DISJ}_n$, the conditional information cost of every $\varepsilon$-error protocol decomposes additively across $n$ coordinates, yielding $I(X, Y; \Pi(X, Y) \mid D) = \Omega(n)$.

## Statement

Let $n \ge 1$ and $0 \le \varepsilon < 1/4$. Let $D = (D_1, \dots, D_n)$ be uniformly distributed on $\{A, B\}^n$, and given $D$, draw $(X_i, Y_i)$ independently across $i \in [n]$ by fixing $Y_i = 0$ and drawing $X_i \sim \mathrm{Unif}(\{0,1\})$ when $D_i = A$, and fixing $X_i = 0$ and drawing $Y_i \sim \mathrm{Unif}(\{0,1\})$ when $D_i = B$. Then for every public-coin protocol $\Pi$ computing $\mathrm{DISJ}_n$ with worst-case error at most $\varepsilon$,

$$
\operatorname{cost}(\Pi) \ge I\bigl(X, Y;\; \Pi(X, Y) \mid D\bigr) \ge n \cdot \mathrm{IC}_{\varepsilon}(\mathrm{AND}_2, \mu_0) \ge \frac{n}{4}\bigl(1 - 2\sqrt{\varepsilon}\bigr),
$$

where $\mathrm{IC}_{\varepsilon}(\mathrm{AND}_2, \mu_0)$ is the conditional information cost of two-bit $\mathrm{AND}$ under the single-coordinate collapsing distribution $\mu_0$. Taking the minimum over $\Pi$ recovers $R_{\varepsilon}(\mathrm{DISJ}_n) = \Omega(n)$.

## Expansion

Decompose the Bar-Yossef–Jayram–Kumar–Sivakumar proof into four lemmas:

1. *Conditional information cost and direct sum*: prove that for any product-conditioned collapsing distribution $(X, Y \mid D)$, $I(X, Y; \Pi \mid D) \ge \sum_{i=1}^n I(X_i, Y_i; \Pi \mid D)$ by superadditivity of mutual information on conditionally independent coordinates.
2. *Embedding $\mathrm{AND}_2$ into coordinate $i$*: show that any $\varepsilon$-error protocol for $\mathrm{DISJ}_n$ yields an $\varepsilon$-error protocol for $\mathrm{AND}_2$ with conditional information cost at most $I(X_i, Y_i; \Pi \mid D)$.
3. *Hellinger distance and cut-and-paste*: prove that squared Hellinger distance $h^2(\Pi(0,0), \Pi(1,1)) = h^2(\Pi(0,1), \Pi(1,0))$ for transcript distributions of any two-party protocol (the Pythagorean / cut-and-paste lemma).
4. *Single-coordinate lower bound*: relate Jensen–Shannon divergence to squared Hellinger distance and total variation error $\varepsilon$ to deduce a lower bound of $(1 - 2\sqrt{\varepsilon}) / 4$ on $\mathrm{IC}_{\varepsilon}(\mathrm{AND}_2, \mu_0)$.

## Depends on

- [Set intersection function](../../randomized-and-distributional-communication/randomized-communication-protocols/disj-fn.md)
- [Randomized communication complexity](../../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md)

## Proof depends on

- [Set intersection function](../../randomized-and-distributional-communication/randomized-communication-protocols/disj-fn.md)
- [Randomized communication complexity](../../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md)

## Background

- [Randomized communication complexity of disjointness](../../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity-disj-fn-ge.md): Kalyanasundaram–Schnitger / Razborov linear lower bound $R_\varepsilon(\mathrm{DISJ}_n) = \Omega(n)$.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, Theorem 6.6, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006).
