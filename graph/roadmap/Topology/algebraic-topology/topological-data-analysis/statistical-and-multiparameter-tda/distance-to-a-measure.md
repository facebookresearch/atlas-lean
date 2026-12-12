# Distance-to-a-measure function

For a Borel probability measure $\mu$ on $\mathbb{R}^d$ and mass parameter $m_0 \in (0, 1]$, the distance-to-a-measure (DTM) function $d_{\mu, m_0}(x)$ averages the squared smallest ball radii enclosing mass $m \in (0, m_0]$ around $x$, regularizing the support distance against isolated outliers.

Let $\mu$ be a Borel probability measure on $\mathbb{R}^d$ ($d \ge 1$) with finite second moment $\int_{\mathbb{R}^d} \|y\|_2^2\,d\mu(y) < \infty$, and let $m_0 \in (0, 1]$. For each $x \in \mathbb{R}^d$ and $m \in (0, 1]$, define the pseudo-distance

$$\delta_{\mu, m}(x) = \inf\bigl\{r \ge 0 : \mu(\bar{B}(x, r)) \ge m\bigr\}.$$

The *distance-to-a-measure (DTM) function* with parameter $m_0$ is

$$d_{\mu, m_0}(x) = \left(\frac{1}{m_0} \int_0^{m_0} \delta_{\mu, m}(x)^2\,dm\right)^{1/2}.$$

Equivalently, $d_{\mu, m_0}(x)$ admits the variational power-distance representation over all positive Borel sub-measures $\sigma \le \mu$ of total mass $\sigma(\mathbb{R}^d) = m_0$:

$$d_{\mu, m_0}(x)^2 = \inf_{\substack{\sigma \le \mu \\ \sigma(\mathbb{R}^d) = m_0}} \frac{1}{m_0} \int_{\mathbb{R}^d} \|x - y\|_2^2\,d\sigma(y) = \inf_{\substack{\sigma \le \mu \\ \sigma(\mathbb{R}^d) = m_0}} \Bigl(\|x - c(\sigma)\|_2^2 + V(\sigma)\Bigr),$$

where $c(\sigma) = \frac{1}{m_0}\int y\,d\sigma(y)$ is the barycenter and $V(\sigma) = \frac{1}{m_0}\int \|y - c(\sigma)\|_2^2\,d\sigma(y)$ is the variance of $\sigma/m_0$. In particular, $d_{\mu, m_0}$ is $1$-Lipschitz on $\mathbb{R}^d$ and $d_{\mu, m_0}^2$ is $1$-semiconcave. When $\mu = \frac{1}{n}\sum_{i=1}^n \delta_{x_i}$ is an empirical measure and $k = m_0 n \in \{1, \dots, n\}$, $d_{\mu, m_0}(x)^2$ equals the mean squared distance from $x$ to its $k$ nearest neighbors in $\{x_1, \dots, x_n\}$.

## Depends on

- [Kantorovich cost](../../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/kantorovich-cost.md)

## Proof depends on

- [Kantorovich cost](../../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/kantorovich-cost.md)

## Sources

- F. Chazal, D. Cohen-Steiner, and Q. Mérigot, [Geometric inference for probability measures](https://doi.org/10.1007/s10208-011-9098-0), *Foundations of Computational Mathematics* 11 (2011), 733–751, Definition 3.2 and Proposition 3.1.
- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [Robust topological inference: distance to a measure and kernel distance](https://www.jmlr.org/papers/v18/15-484.html), *Journal of Machine Learning Research* 18(159) (2017), 1–40, §2.2.
