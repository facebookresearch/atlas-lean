# Strict reverse deficiency lower bound for Gaussian location experiments

For real Gaussian location experiments with $0 < \sigma_1 < \sigma_2$, testing $\theta = 0$ against $\theta = h > 0$ gives $\delta(\mathcal{E}_2, \mathcal{E}_1) \ge 2\Phi(\frac{h}{2\sigma_1}) - 2\Phi(\frac{h}{2\sigma_2}) > 0$; for $\sigma_1 = 1$, $\sigma_2 = 2$, $h = 2$, this yields $\delta(\mathcal{E}_2, \mathcal{E}_1) \ge 0.29976\ldots > 0$.

Let $0 < \sigma_1 < \sigma_2$, and consider $\mathcal{E}_1 = \{N(\theta, \sigma_1^2) : \theta \in \mathbb{R}\}$ and $\mathcal{E}_2 = \{N(\theta, \sigma_2^2) : \theta \in \mathbb{R}\}$ on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. Then for every $h > 0$:

1. Under the $L^1$-norm convention $\delta(\mathcal{E}_2, \mathcal{E}_1) = \inf_K \sup_{\theta \in \mathbb{R}} \|K N(\theta, \sigma_2^2) - N(\theta, \sigma_1^2)\|_1$,

$$
\delta(\mathcal{E}_2, \mathcal{E}_1) \ge d_{\mathrm{TV}}\bigl(N(0, \sigma_1^2), N(h, \sigma_1^2)\bigr) - d_{\mathrm{TV}}\bigl(N(0, \sigma_2^2), N(h, \sigma_2^2)\bigr) = 2\Phi\!\left(\frac{h}{2\sigma_1}\right) - 2\Phi\!\left(\frac{h}{2\sigma_2}\right) > 0,
$$

and equivalently under the half-normalized convention $\delta_{\mathrm{TV}}(\mathcal{E}_2, \mathcal{E}_1) = \frac{1}{2}\delta(\mathcal{E}_2, \mathcal{E}_1)$,

$$
\delta_{\mathrm{TV}}(\mathcal{E}_2, \mathcal{E}_1) \ge \Phi\!\left(\frac{h}{2\sigma_1}\right) - \Phi\!\left(\frac{h}{2\sigma_2}\right) > 0.
$$

2. *Worked specialization ($\sigma_1 = 1$, $\sigma_2 = 2$, $h = 2$):* writing $\mathrm{TV}_1 = 2\Phi(1) - 1 = 0.68268949\ldots$ and $\mathrm{TV}_2 = 2\Phi(1/2) - 1 = 0.38292492\ldots$, one obtains

$$
\delta(\mathcal{E}_2, \mathcal{E}_1) \ge \mathrm{TV}_1 - \mathrm{TV}_2 = 2\Phi(1) - 2\Phi(1/2) = 0.29976456\ldots > 0.2997 > 0,
$$

and $\delta_{\mathrm{TV}}(\mathcal{E}_2, \mathcal{E}_1) \ge \Phi(1) - \Phi(1/2) = 0.14988228\ldots > 0.1498 > 0$. Combined with $\delta(\mathcal{E}_1, \mathcal{E}_2) = 0$, this establishes the strict Blackwell dominance $\mathcal{E}_1 \succ \mathcal{E}_2$ and $\Delta(\mathcal{E}_1, \mathcal{E}_2) = \delta(\mathcal{E}_2, \mathcal{E}_1) > 0$.

## Proof sketch

Let $K$ be any Markov kernel on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$ and set $\varepsilon = \sup_{\theta \in \mathbb{R}} \|K N(\theta, \sigma_2^2) - N(\theta, \sigma_1^2)\|_1$. By the triangle inequality for the $L^1$ total-variation norm and the data-processing inequality $\|K\mu - K\nu\|_1 \le \|\mu - \nu\|_1$,

$$
\|N(0, \sigma_1^2) - N(h, \sigma_1^2)\|_1 \le \|N(0, \sigma_1^2) - K N(0, \sigma_2^2)\|_1 + \|K N(0, \sigma_2^2) - K N(h, \sigma_2^2)\|_1 + \|K N(h, \sigma_2^2) - N(h, \sigma_1^2)\|_1
$$

$$
\le 2\varepsilon + \|N(0, \sigma_2^2) - N(h, \sigma_2^2)\|_1.
$$

Dividing by $2$, applying $\|\mu - \nu\|_1 = 2\,d_{\mathrm{TV}}(\mu, \nu)$, and taking the infimum over $K$ yields $\delta(\mathcal{E}_2, \mathcal{E}_1) \ge d_{\mathrm{TV}}(N(0, \sigma_1^2), N(h, \sigma_1^2)) - d_{\mathrm{TV}}(N(0, \sigma_2^2), N(h, \sigma_2^2))$. Substituting the exact Gaussian total-variation identity $d_{\mathrm{TV}}(N(0, \sigma^2), N(h, \sigma^2)) = 2\Phi(h/(2\sigma)) - 1$ gives $2\Phi(h/(2\sigma_1)) - 2\Phi(h/(2\sigma_2))$, which is strictly positive because $h/(2\sigma_1) > h/(2\sigma_2)$ and $\Phi$ is strictly increasing on $\mathbb{R}$. Evaluating $\Phi(1) = 0.84134474\ldots$ and $\Phi(1/2) = 0.69146246\ldots$ yields the numerical lower bounds.

## Depends on

- [Gaussian location convolution kernel dominance](gaussian-location-convolution-kernel-dominance.md)
- [Exact total-variation distance between shifted real Gaussians](gaussian-location-total-variation-identity.md)
- [One-sided Le Cam deficiency](../le-cam-deficiency-and-torgersen-comparison/le-cam-deficiency.md)
- [Le Cam pseudometric and experiment types](../le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)

## Proof depends on

- [Exact total-variation distance between shifted real Gaussians](gaussian-location-total-variation-identity.md)
- [Torgersen's zonoid and Lorenz-curve characterization for dichotomies](../le-cam-deficiency-and-torgersen-comparison/torgersen-zonoid-and-lorenz-curve-for-dichotomies.md)
- [Data-processing inequality for total variation](../../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/total-variation-dist-comp-le-self.md)
- [Triangle inequality for total variation distance](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-triangle.md)

## Sources

- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 7.5, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- L. Le Cam and G. L. Yang, *Asymptotics in Statistics: Some Basic Concepts*, 2nd ed., Springer, 2000, Chapter 1, Section 1.2, [DOI:10.1007/978-1-4612-1166-2](https://doi.org/10.1007/978-1-4612-1166-2).
