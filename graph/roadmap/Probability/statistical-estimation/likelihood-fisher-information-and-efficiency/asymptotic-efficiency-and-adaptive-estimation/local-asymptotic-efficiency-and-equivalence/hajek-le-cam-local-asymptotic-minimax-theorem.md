# Hájek–Le Cam local asymptotic minimax theorem

For any sequence of local experiments $\mathcal{E}_n$ converging weakly to the Gaussian shift experiment $\mathcal{G}_I$ ($I \succ 0$ on $\mathbb{R}^d$) and any bowl-shaped loss $\ell : \mathbb{R}^d \to [0, \infty)$, every sequence of estimators $T_n$ (regular or not) satisfies $\sup_{K \text{ finite}} \liminf_n \sup_{h \in K} \mathbb{E}_{P_{n, h}}[\ell(T_n - h)] \ge \int \ell\,dN_d(0, I^{-1})$.

Let $d \ge 1$, let $I \in \mathbb{R}^{d \times d}$ be symmetric positive definite ($I \succ 0$), and let $\mathcal{E}_n = (\mathcal{X}_n, \mathcal{A}_n, \{P_{n, h} : h \in \mathbb{R}^d\})$ converge weakly to the Gaussian shift experiment $\mathcal{G}_I = \{N_d(h, I^{-1}) : h \in \mathbb{R}^d\}$. Let $\ell : \mathbb{R}^d \to [0, \infty)$ be any bowl-shaped loss function ($\ell(-x) = \ell(x)$ and $\{x \in \mathbb{R}^d : \ell(x) \le c\}$ convex and closed for every $c \ge 0$). Then for every sequence of randomized (or measurable deterministic) $\mathbb{R}^d$-valued estimators $T_n$ in $\mathcal{E}_n$,

$$
\sup_{K \subset \mathbb{R}^d \text{ finite}} \liminf_{n \to \infty} \sup_{h \in K} \mathbb{E}_{P_{n, h}}\bigl[\ell(T_n - h)\bigr] \ge \int_{\mathbb{R}^d} \ell(z)\,N_d(0, I^{-1})(dz)
$$

in $[0, \infty]$, where the outer supremum runs over all finite nonempty subsets $K \subset \mathbb{R}^d$. No regularity assumption on $(T_n)$ is required, ruling out uniform risk improvement even for superefficient estimators such as Hodges' estimator.

## Proof sketch

Fix any truncation level $M > 0$ and set $\ell_M(x) = \min(\ell(x), M) \in [0, M]$, which remains bowl-shaped with closed convex symmetric sublevel sets $C_c = \{x \in \mathbb{R}^d : \ell_M(x) \le c\}$. For any smoothing scale $\delta > 0$, define $g_{c, \delta}(x) = \min(1, d(x, C_c)/\delta)$ and the lower approximation

$$
\ell_{M, \delta}(x) = \int_0^M g_{c, \delta}(x)\,dc = \int_0^M \min\!\left(1,\, \frac{d(x, C_c)}{\delta}\right) dc \in [0, M].
$$

For each $c \in [0, M]$, the integrand $g_{c, \delta}$ is bowl-shaped (its sublevel sets $\{x : g_{c, \delta}(x) \le t\} = C_c + t\delta\bar{B}$ for $t \in [0, 1)$ are closed, convex, and centrally symmetric) and $(1/\delta)$-Lipschitz; therefore $\ell_{M, \delta}$ is $(M/\delta)$-Lipschitz continuous on $\mathbb{R}^d$ and satisfies $0 \le \ell_{M, \delta}(x) \le \ell_M(x)$ with $\ell_{M, \delta}(x) \uparrow \ell_M(x)$ pointwise as $\delta \downarrow 0$.

Fix a variance parameter $\sigma^2 > 0$ and consider the conjugate Gaussian prior $\Pi_\sigma = N_d(0, \sigma^2 I_d)$ on $h \in \mathbb{R}^d$ in $\mathcal{G}_I$. Given $X \sim N_d(h, I^{-1})$, the posterior law of $h$ given $X$ is $N_d(V_\sigma I X, V_\sigma)$ with $V_\sigma = (I + \sigma^{-2} I_d)^{-1} \succ 0$. Applying Anderson's lemma to each bowl-shaped integrand $g_{c, \delta}$ minimizes $\int g_{c, \delta}(a - h)\,N_d(V_\sigma I x, V_\sigma)(dh)$ at $a = V_\sigma I x$ simultaneously for every $c \in [0, M]$; integrating over $c \in [0, M]$ by Fubini–Tonelli shows that $a = V_\sigma I x$ minimizes the posterior expected $\ell_{M, \delta}$-loss, yielding the exact limit Bayes risk $r_{\Pi_\sigma}(\mathcal{G}_I, \ell_{M, \delta}) = \int_{\mathbb{R}^d} \ell_{M, \delta}(z)\,N_d(0, V_\sigma)(dz)$.

Now let $K \subset \mathbb{R}^d$ be any finite nonempty set and let $\pi$ be a probability measure on $K$. By weak convergence $\Delta(\mathcal{E}_{n, K}, \mathcal{G}_{I, K}) \to 0$, there exist transitions $S_{n, K} : L(\mathcal{G}_{I, K}) \to L(\mathcal{E}_{n, K})$ with $\sup_{h \in K} \|S_{n, K} N_d(h, I^{-1}) - P_{n, h}\|_1 \to 0$. Composing any randomized estimator $\rho_n$ (values in the standard Borel space $\mathbb{R}^d$) with $S_{n, K}$ produces a transition from the dominated experiment $\mathcal{G}_{I, K}$ into $\mathrm{ca}(\mathbb{R}^d)$, which by realization of transitions by Markov kernels is represented by a Markov kernel $\tilde{\rho}_{n, K}$ in $\mathcal{G}_{I, K}$ with $\sup_{h \in K} |R_n(h, \rho_n; \ell_{M, \delta}) - R_{\mathcal{G}_I}(h, \tilde{\rho}_{n, K}; \ell_{M, \delta})| \le \frac{M}{2}\sup_{h \in K} \|S_{n, K} N_d(h, I^{-1}) - P_{n, h}\|_1 \to 0$. Hence $\liminf_n \sup_{h \in K} \mathbb{E}_{P_{n, h}}[\ell_{M, \delta}(T_n - h)] \ge r_\pi(\mathcal{G}_{I, K}, \ell_{M, \delta})$.

Because $\ell_{M, \delta}$ is $(M/\delta)$-Lipschitz and $h \mapsto N_d(h, I^{-1})$ is uniformly continuous in total-variation norm, the risk map $h \mapsto R_{\mathcal{G}_I}(h, \rho; \ell_{M, \delta})$ is equicontinuous across all rules $\rho$ in $\mathcal{G}_I$. Approximating $\Pi_\sigma$ by finitely supported discrete priors $\pi$ on finite nets $K \subset \overline{B}(0, R)$ therefore drives $r_\pi(\mathcal{G}_{I, K}, \ell_{M, \delta}) \to r_{\Pi_\sigma}(\mathcal{G}_I, \ell_{M, \delta})$ uniformly over all rules $\rho$. Thus $\sup_{K \text{ finite}} \liminf_n \sup_{h \in K} \mathbb{E}_{P_{n, h}}[\ell(T_n - h)] \ge \int \ell_{M, \delta}\,dN_d(0, V_\sigma)$. Letting $\sigma \to \infty$ (via Scheffé's lemma for $N_d(0, V_\sigma) \to N_d(0, I^{-1})$), then $\delta \downarrow 0$, and finally $M \to \infty$ (both by monotone convergence) yields $\int_{\mathbb{R}^d} \ell(z)\,N_d(0, I^{-1})(dz)$.

## Depends on

- [Weak convergence of statistical experiments](../weak-convergence-of-experiments/weak-convergence-of-experiments.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Anderson's lemma for Gaussian convolutions](anderson-lemma-for-gaussian-convolutions.md)

## Proof depends on

- [Realization of abstract transitions by Markov kernels](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/transition-realization-by-markov-kernel.md)
- [Anderson's lemma for Gaussian convolutions](anderson-lemma-for-gaussian-convolutions.md)
- [Weak convergence of statistical experiments](../weak-convergence-of-experiments/weak-convergence-of-experiments.md)

## Sources

- J. Hájek, "Local asymptotic minimax and admissibility in estimation", *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability*, Vol. 1, University of California Press, 1972, 175–194, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Sixth-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Local-asymptotic-minimax-and-admissibility-in-estimation/bsmsp/1200514101).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorems 8.11 and 9.4, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 83.14, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
