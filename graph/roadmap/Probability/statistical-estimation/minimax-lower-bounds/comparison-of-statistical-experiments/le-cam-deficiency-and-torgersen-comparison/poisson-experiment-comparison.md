# Comparison of scaled Poisson experiments

For scaled Poisson experiments $\mathcal{E}_a = \{\mathrm{Pois}(a\theta) : \theta \ge 0\}$ and $\mathcal{F}_b = \{\mathrm{Pois}(b\theta) : \theta \ge 0\}$ with $a, b > 0$, $\mathcal{E}_a$ Blackwell dominates $\mathcal{F}_b$ if and only if $a \ge b$, via binomial thinning when $a \ge b$ and with strict deficiency $\delta(\mathcal{E}_a, \mathcal{F}_b) \ge e^{-a} - e^{-b} > 0$ when $a < b$.

Let $a, b > 0$ and $\Theta = [0, \infty)$. Define the Poisson experiments on $(\mathbb{N}, 2^{\mathbb{N}})$ by

$$
\mathcal{E}_a = \bigl(\mathbb{N}, 2^{\mathbb{N}}, \{\mathrm{Pois}(a\theta) : \theta \ge 0\}\bigr), \qquad \mathcal{F}_b = \bigl(\mathbb{N}, 2^{\mathbb{N}}, \{\mathrm{Pois}(b\theta) : \theta \ge 0\}\bigr),
$$

with $\mathrm{Pois}(0) = \delta_0$. Then:

1. $\mathcal{E}_a \succeq \mathcal{F}_b$ (equivalently $\delta(\mathcal{E}_a, \mathcal{F}_b) = 0$) if and only if $a \ge b$.
2. When $a \ge b$, the binomial thinning kernel $K(n, \{k\}) = \binom{n}{k} (b/a)^k (1 - b/a)^{n - k}$ ($0 \le k \le n$) satisfies $K\,\mathrm{Pois}(a\theta) = \mathrm{Pois}(b\theta)$ for every $\theta \ge 0$.
3. When $a < b$, the one-sided deficiency satisfies the strict lower bound

$$
\delta(\mathcal{E}_a, \mathcal{F}_b) \ge e^{-a} - e^{-b} > 0
$$

in $L^1$-norm units (equivalently $\delta_{\mathrm{TV}}(\mathcal{E}_a, \mathcal{F}_b) \ge \frac{1}{2}(e^{-a} - e^{-b}) > 0$ in supremum-over-events units).

## Proof sketch

When $a \ge b > 0$, the ratio $p = b/a$ lies in $(0, 1]$, and binomial thinning of a Poisson law proves that if $N \sim \mathrm{Pois}(a\theta)$ and $\tilde{N} \mid N \sim \mathrm{Bin}(N, b/a)$, then $\tilde{N} \sim \mathrm{Pois}(a\theta \cdot (b/a)) = \mathrm{Pois}(b\theta)$ for all $\theta \ge 0$ (including $\theta = 0$, where both sides are $\delta_0$). Thus $K\,\mathrm{Pois}(a\theta) = \mathrm{Pois}(b\theta)$ and $\delta(\mathcal{E}_a, \mathcal{F}_b) = 0$.

Conversely, suppose $0 < a < b$. Restrict both experiments to the dichotomy $\Theta_0 = \{0, 1\}$. Because $\mathrm{Pois}(0) = \delta_0$ puts mass $1$ at $\{0\}$ while $\mathrm{Pois}(c)(\{0\}) = e^{-c}$ for any $c > 0$, the exact total-variation distance is $d_{\mathrm{TV}}(\mathrm{Pois}(0), \mathrm{Pois}(c)) = 1 - e^{-c}$. Applying Torgersen's dichotomy deficiency bound at $t = 1/2$ (or the triangle inequality and TV data processing) gives

$$
\delta(\mathcal{E}_a, \mathcal{F}_b) \ge d_{\mathrm{TV}}(\mathrm{Pois}(0), \mathrm{Pois}(b)) - d_{\mathrm{TV}}(\mathrm{Pois}(0), \mathrm{Pois}(a)) = (1 - e^{-b}) - (1 - e^{-a}) = e^{-a} - e^{-b} > 0,
$$

so $\mathcal{E}_a \not\succeq \mathcal{F}_b$.

## Depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Binomial thinning of a Poisson law](../../../../distributions/discrete/poisson-laws-and-binomial-thinning/binomial-thinning-poisson-measure.md)

## Proof depends on

- [Binomial thinning of a Poisson law](../../../../distributions/discrete/poisson-laws-and-binomial-thinning/binomial-thinning-poisson-measure.md)
- [Torgersen's zonoid and Lorenz-curve characterization for dichotomies](torgersen-zonoid-and-lorenz-curve-for-dichotomies.md)
- [Data-processing inequality for total variation](../../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/total-variation-dist-comp-le-self.md)

## Sources

- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Example 7.1.3 and Section 7.4, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- E. N. Torgersen, "Comparison of translation experiments", *Annals of Mathematical Statistics* 43(5) (1972), 1383–1399, [DOI:10.1214/aoms/1177692372](https://doi.org/10.1214/aoms/1177692372).
