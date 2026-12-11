# One-way randomized lower bound for the Indexing problem

For every integer $n \ge 1$ and real error bound $0 \le \varepsilon < 1/2$, the total Indexing function $\mathrm{INDEX}_n(x, i) = x_i$, with $x \in \{0,1\}^n$ and indices $i \in \{0,\dots,n-1\}$, has worst-case public-coin one-way randomized communication complexity $R_{\varepsilon}^{\to}(\mathrm{INDEX}_n) \ge (1 - H_2(\varepsilon)) n$, measured in Alice's bits, where $H_2(\varepsilon) = [-\varepsilon\ln\varepsilon-(1-\varepsilon)\ln(1-\varepsilon)]/\ln 2$ with the convention $0\ln 0=0$.

## Statement

For $n \ge 1$, define $\mathrm{INDEX}_n : \{0,1\}^n \times \{1, \dots, n\} \to \{0,1\}$ by $\mathrm{INDEX}_n(x, i) = x_i$. For every $0 \le \varepsilon < 1/2$, let $H_2(\varepsilon)$ denote the binary entropy function (with $0 \log_2 0 = 0$):

$$
H_2(\varepsilon) = -\varepsilon \log_2 \varepsilon - (1 - \varepsilon) \log_2(1 - \varepsilon).
$$

Then

$$
R_{\varepsilon}^{\to}(\mathrm{INDEX}_n) \ge \bigl(1 - H_2(\varepsilon)\bigr) n.
$$

## Sources

- F. Ablayev, "Lower bounds for one-way probabilistic communication complexity and their application to space complexity", *Theoretical Computer Science* 157(2):139–159, 1996, [https://doi.org/10.1016/0304-3975(95)00157-3](https://doi.org/10.1016/0304-3975(95)00157-3).
- I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity", *Computational Complexity* 8(1):21–49, 1999, Theorem 3.2, [https://doi.org/10.1007/s000370050018](https://doi.org/10.1007/s000370050018).
