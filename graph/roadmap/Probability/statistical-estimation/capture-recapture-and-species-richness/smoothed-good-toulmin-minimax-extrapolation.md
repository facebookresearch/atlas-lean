# Minimax extrapolation of unseen species by the Smoothed Good–Toulmin estimator

Let $p$ be an unknown discrete probability distribution on a countable alphabet $\mathcal{X}$. Under the Poisson sampling model with parameters $n \in \mathbb{N}$ and $m = t n$ ($t \ge 1$), draw $N \sim \mathrm{Poi}(n)$ and independently $M \sim \mathrm{Poi}(m)$ i.i.d. observations from $p$, forming the initial sample $S_{\mathrm{old}} = \{X_1, \dots, X_N\}$ and the new sample $S_{\mathrm{new}} = \{X_{N+1}, \dots, X_{N+M}\}$. Let $\Phi_i$ ($i \ge 1$) denote the prevalence (number of symbols appearing exactly $i$ times in $X_1, \dots, X_N$), let $\Phi_+ = \sum_{i=1}^{\infty} \Phi_i = |S_{\mathrm{old}}|$ be the number of distinct observed symbols, and let

$$U = |S_{\mathrm{new}} \setminus S_{\mathrm{old}}|$$

be the number of hitherto unseen symbols observed in the new sample. Measure any estimator $U^E$ of $U$ by its worst-case normalized mean-square error (NMSE) over all discrete distributions $p$:

$$\mathcal{E}_{n,t}(U^E) = \sup_{p}\,\mathbb{E}_p\!\left[\left(\frac{U^E - U}{nt}\right)^2\right].$$

For a $\mathbb{Z}_+$-valued random variable $L$ independent of the sample, the **Smoothed Good–Toulmin (SGT) estimator** averages the truncated Good–Toulmin series over the random cutoff $L$:

$$U_L = \mathbb{E}_L\!\left[-\sum_{i=1}^{L} (-t)^i \Phi_i\right] = -\sum_{i=1}^{\infty} (-t)^i\,\mathbb{P}(L \ge i)\,\Phi_i.$$

**Theorem.**

1. *(General MSE bound.)* For every $\mathbb{Z}_+$-valued random variable $L$ and every $t \ge 1$,

$$\mathbb{E}_p\bigl[(U_L - U)^2\bigr] \le \mathbb{E}_p[\Phi_+]\,\bigl(\mathbb{E}[t^L]\bigr)^2 + \mathbb{E}_p[U] + \bigl(\mathbb{E}_p[\Phi_+] + \mathbb{E}_p[U]\bigr)^2\,\xi_L(t)^2,$$

where

$$\xi_L(t) = \max_{0 \le s < \infty}\left|\mathbb{E}\!\left[\frac{(-s)^L}{L!}\right]\right| e^{-s/t}.$$

2. *(Upper bounds for Poisson and binomial smoothing.)* For $t = 1$, the unsmoothed Good–Toulmin estimator ($L = \infty$) is unbiased and satisfies $\mathcal{E}_{n,1}(U_{\mathrm{GT}}) \le 2/n$. For all $t > 1$ and $n \in \mathbb{N}$, the SGT estimator satisfies: (a) with $L \sim \mathrm{Poi}(r)$ and $r = \frac{1}{2t}\log_e\!\frac{n(t+1)^2}{t-1}$, $\mathcal{E}_{n,t}(U_L) \lesssim n^{-1/t}$; (b) with $L \sim \mathrm{Bin}(k, q)$, $k = \bigl\lfloor \frac{1}{2}\log_2\!\frac{n t^2}{t-1} \bigr\rfloor$, and $q = \frac{1}{t+1}$ (the Efron–Thisted estimator), $\mathcal{E}_{n,t}(U_L) \lesssim n^{-\log_2(1 + 1/t)}$; and (c) with $L \sim \mathrm{Bin}(k, q)$, $k = \bigl\lfloor \frac{1}{2}\log_3\!\frac{n t^2}{t-1} \bigr\rfloor$, and $q = \frac{2}{t+2}$, $\mathcal{E}_{n,t}(U_L) \lesssim n^{-\log_3(1 + 2/t)}$. Since $\log_3(1 + 2/t) \ge \log_2(1 + 1/t) \ge 1/t$ for all $t \ge 1$, all three satisfy $\mathcal{E}_{n,t}(U_L) \lesssim n^{-1/t}$. The analogous upper bounds hold under the multinomial, Bernoulli-product, and hypergeometric sampling models; in arXiv:1511.07428v3 the binomial cutoff $k$ uses $\lceil \cdot \rceil$ and gives explicit constants $c_t \le 3$ for Poisson smoothing and $c_t, c'_t \le 6$ for binomial smoothing.

3. *(Matching minimax lower bound and predictability horizon.)* There exist universal constants $c, c' > 0$ such that for all $t \ge c$, $n \in \mathbb{N}$, and every estimator $U^E$ (under both the Poisson and multinomial sampling models),

$$\mathcal{E}_{n,t}(U^E) \gtrsim \frac{1}{n^{c'/t}}.$$

Consequently, for every target NMSE $\delta > 0$, the largest extrapolation factor $t$ achieving $\mathcal{E}_{n,t}(U^E) < \delta$ satisfies

$$\max\bigl\{t : \mathcal{E}_{n,t}(U^E) < \delta \text{ for some } U^E\bigr\} \asymp \frac{\log n}{\log(1/\delta)}.$$

## Informally uses

- [The Good–Turing identity for the missing mass](good-turing/expect-missing-mass.md)
- [Expected frequency spectrum and discovery curve of a variant-frequency histogram](../../../Biology/statistical-genetics/variant-calling-and-interpretation/gene-constraint-scores-pli-and-loeuf/unseen-variant-frequency-estimation/expected-frequency-spectrum-and-discovery-curve.md)

## Expansion

1. Establish the bias–variance identity for general linear estimators $U_h = \sum_{i=1}^\infty h_i \Phi_i$ under Poisson sampling (Lemma 1): $\mathbb{E}[U_h - U] = \sum_x e^{-\lambda_x}(h(\lambda_x) - (1 - e^{-t\lambda_x}))$ with $\lambda_x = n p_x$ and $h(y) = \sum_{i=1}^\infty h_i y^i/i!$, and $\mathrm{Var}(U_h - U) \le \mathbb{E}[\Phi_+]\sup_{i \ge 1} h_i^2 + \mathbb{E}[U]$.
2. Derive Theorem 3 by substituting the SGT power series $h_L(y) = -\sum_{i=1}^\infty (-yt)^i \mathbb{P}(L \ge i)/i!$, bounding $|h_i^L| \le \mathbb{E}[t^L]$ and bounding the bias via the integral remainder of the Taylor series of $e^{-yt}$, which introduces $\xi_L(t)$.
3. Evaluate $\mathbb{E}[t^L] = e^{r(t-1)}$ and $\mathbb{E}[(-s)^L / L!] = e^{-r} J_0(2\sqrt{sr})$ for $L \sim \mathrm{Poi}(r)$ (using $|J_0| \le 1$ to get $\xi_L(t) \le e^{-r}$), and the corresponding binomial bounds for $q = 1/(t+1)$ and $q = 2/(t+2)$, then optimize over $r$ and $k$ to obtain Theorem 1 and Table 1.
4. Prove the minimax lower bound (Theorem 2) by constructing a pair of discrete distributions with matching low-order moments via best polynomial approximation / Le Cam's two-point method, and combine Theorems 1 and 2 to deduce Corollary 1.

## Sources

- A. Orlitsky, A. T. Suresh, and Y. Wu, "Optimal prediction of the number of unseen species", *Proceedings of the National Academy of Sciences* 113(47) (2016), 13283–13288, <https://doi.org/10.1073/pnas.1607774113> (PMC5127330), Section "Methodology and Results", Theorems 1–2, Corollary 1, Table 1, and Section "Theory", Eqs. [1]–[6], Lemma 1, Theorem 3.
- Preprint with explicit constants and proofs: A. Orlitsky, A. T. Suresh, and Y. Wu, "Estimating the number of unseen species: A bird in the hand is worth $\log n$ in the bush", arXiv:1511.07428v3 (2016), <https://doi.org/10.48550/arXiv.1511.07428>, Theorems 1–3 and Corollaries 1–3.
