# Brown–Low asymptotic equivalence of nonparametric regression and Gaussian white noise

Over a Hölder ball $\Sigma(\beta, L, M)$ on $[0, 1]$ with smoothness $\beta > 1/2$, the fixed-design Gaussian nonparametric regression experiment $Y_{n,i} = f(i/n) + \sigma(i/n)\varepsilon_i$ ($i = 1, \dots, n$) is asymptotically equivalent in global Le Cam distance to the Gaussian white noise experiment $dY_t = f(t)\,dt + n^{-1/2}\sigma(t)\,dW_t$.

Let $\beta > 1/2$, $L > 0$, $M > 0$, and let $\Sigma(\beta, L, M)$ be the Hölder ball of functions $f : [0, 1] \to \mathbb{R}$ satisfying $\|f\|_\infty \le M$ and, writing $k = \lceil \beta \rceil - 1$ for the largest integer strictly less than $\beta$ (so $k = 0$ when $1/2 < \beta \le 1$), $f$ is $k$-times differentiable with $|f^{(k)}(x) - f^{(k)}(y)| \le L |x - y|^{\beta - k}$ for all $x, y \in [0, 1]$. Let $\sigma : [0, 1] \to [\sigma_{\min}, \sigma_{\max}]$ ($0 < \sigma_{\min} \le \sigma_{\max} < \infty$) be a known variance function satisfying a Hölder condition of order $\gamma > 1/2$.

For each $n \ge 1$, define two statistical experiments indexed by the common infinite-dimensional parameter space $\Theta = \Sigma(\beta, L, M)$:

1. $\mathcal{E}_n$: observation of $Y_{n,1}, \dots, Y_{n,n}$ with $Y_{n,i} = f(i/n) + \sigma(i/n)\varepsilon_i$ where $\varepsilon_1, \dots, \varepsilon_n \stackrel{\mathrm{i.i.d.}}{\sim} N(0, 1)$.
2. $\mathcal{G}_n$: the Gaussian white noise experiment observing $(Y_t)_{t \in [0, 1]}$ solving $dY_t = f(t)\,dt + n^{-1/2}\sigma(t)\,dW_t$, where $(W_t)_{t \in [0, 1]}$ is standard Brownian motion on $[0, 1]$.

Then $\mathcal{E}_n$ and $\mathcal{G}_n$ are globally asymptotically equivalent in Le Cam distance:

$$
\lim_{n \to \infty} \Delta(\mathcal{E}_n, \mathcal{G}_n) = 0.
$$

The threshold $\beta > 1/2$ is sharp: Brown and Low (1996, Section 5) show that asymptotic equivalence fails for $\beta \le 1/2$ because discrete sampling at $i/n$ misses local spikes of width $o(1/n)$ that white noise detects.

## Proof sketch

Construct an intermediate piecewise-constant Gaussian experiment $\tilde{\mathcal{E}}_n$ by projecting the white noise path onto the $n$ uniform bins $I_{n,i} = [(i-1)/n, i/n]$ via $\bar{Y}_{n,i} = n \int_{I_{n,i}} dY_t \sim N(\bar{f}_{n,i}, \bar{\sigma}_{n,i}^2)$, where $\bar{f}_{n,i} = n \int_{I_{n,i}} f(t)\,dt$ and $\bar{\sigma}_{n,i}^2 = n \int_{I_{n,i}} \sigma(t)^2\,dt$. Comparing $\mathcal{E}_n$ with $\tilde{\mathcal{E}}_n$ via exact Hellinger / KL distance between independent Gaussians bounds $\Delta(\mathcal{E}_n, \tilde{\mathcal{E}}_n)$ by $O\bigl(\sqrt{\sum_{i=1}^n (f(i/n) - \bar{f}_{n,i})^2} + \sqrt{\sum_{i=1}^n (\sigma(i/n)^2 - \bar{\sigma}_{n,i}^2)^2}\bigr) = O(n^{1/2 - \min(\beta, 1)} + n^{1/2 - \min(\gamma, 1)}) \to 0$ for $\beta, \gamma > 1/2$. Meanwhile, comparing $\tilde{\mathcal{E}}_n$ to $\mathcal{G}_n$ reconstructs the orthogonal Brownian bridge increments inside each bin $I_{n,i}$ with zero mean, incurring total-variation error controlled by the $L^2$-projection residual $\sqrt{n \|f - \bar{f}_n\|_{L^2}^2} = O(n^{1/2 - \min(\beta, 1)}) \to 0$ via the Cameron–Martin formula.

## Expansion

A good expansion breaks this high-level equivalence theorem into three prerequisite sub-results:

1. *Bin-averaged white noise sufficiency and orthogonal Brownian bridge decomposition:* exact equivalence between observing the bin-averaged Gaussian vector $\bar{Y}_{n,i} = n\int_{(i-1)/n}^{i/n} dY_t$ and the full white noise path for piecewise-constant drifts on the uniform grid.
2. *Hölder discretization $L^2$ error bound for $\beta > 1/2$:* uniform estimate $\sup_{f \in \Sigma(\beta, L, M)} n \|f - \bar{f}_n\|_{L^2([0,1])}^2 = O(n^{1 - 2\min(\beta, 1)}) \to 0$ and the matching variance discretization bound for $\gamma > 1/2$.
3. *Cameron–Martin Hellinger/total-variation bound for shifted Gaussian white noise:* exact formula $d_{\mathrm{Hell}}(P_{f, \varepsilon}, P_{g, \varepsilon})^2 = 1 - \exp(-\frac{1}{8\varepsilon^2}\|(f - g)/\sigma\|_{L^2}^2)$ yielding global Le Cam convergence $\Delta(\mathcal{E}_n, \mathcal{G}_n) \to 0$.

## Depends on

- [Le Cam pseudometric and experiment types](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)

## Proof depends on

- [Comparison of linear Gaussian experiments](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/linear-gaussian-experiment-comparison.md)
- [Subadditivity and tensorization of Le Cam deficiency for product experiments](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/product-experiment-deficiency-subadditivity.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Theorem 4.1 and Section 5, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
- I. Grama and M. Nussbaum, "Asymptotic equivalence for nonparametric generalized linear models", *Probability Theory and Related Fields* 111(2) (1998), 167–214, [DOI:10.1007/s004400050166](https://doi.org/10.1007/s004400050166).
