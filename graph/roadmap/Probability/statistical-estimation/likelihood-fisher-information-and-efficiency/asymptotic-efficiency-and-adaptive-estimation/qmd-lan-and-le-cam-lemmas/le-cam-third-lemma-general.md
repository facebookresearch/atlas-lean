# Le Cam's third lemma (general law shift under contiguity)

If $(X_n, dQ_n/dP_n) \xrightarrow{d} (X, V)$ under $P_n$ with $\mathbb{E}[V] = 1$, then $Q_n \lhd P_n$ and $X_n$ converges in distribution under $Q_n$ to the tilted law $L(B) = \mathbb{E}[\mathbf{1}_B(X) V]$; in particular, joint asymptotic normality with covariance $\tau$ shifts the mean of $X_n$ by $\tau$.

Let $(\Omega_n, \mathcal{F}_n)$ be measurable spaces, $P_n, Q_n$ probability measures on $(\Omega_n, \mathcal{F}_n)$, and $X_n : \Omega_n \to \mathbb{R}^k$ ($k \ge 1$) measurable random vectors. Assume that under $P_n$,

$$
\left(X_n,\; \frac{dQ_n}{dP_n}\right) \xrightarrow{d} (X, V) \qquad \text{in } \mathbb{R}^k \times [0, \infty),
$$

where $\mathbb{E}[V] = 1$ (here $dQ_n/dP_n$ is the Radon–Nikodym derivative of the $P_n$-absolutely continuous part of $Q_n$). Then:

1. $Q_n \lhd P_n$, and under $Q_n$, $X_n$ converges in distribution on $\mathbb{R}^k$ to the Borel probability measure $L$ defined by

$$
L(B) = \mathbb{E}\bigl[\mathbf{1}_B(X)\,V\bigr] \qquad \bigl(B \in \mathcal{B}(\mathbb{R}^k)\bigr).
$$

2. *Joint Gaussian specialization:* If under $P_n$, $(X_n, \log(dQ_n/dP_n))$ converges in distribution to the $(k + 1)$-dimensional normal law

$$
N_{k+1}\!\left(\begin{pmatrix} \mu \\ -\frac{1}{2}\sigma^2 \end{pmatrix},\; \begin{pmatrix} \Sigma & \tau \\ \tau^\top & \sigma^2 \end{pmatrix}\right)
$$

with $\mu, \tau \in \mathbb{R}^k$, $\Sigma \in \mathbb{R}^{k \times k}$ symmetric positive semidefinite, and $\sigma^2 \ge 0$, then under $Q_n$, $X_n \xrightarrow{d} N_k(\mu + \tau, \Sigma)$.

## Proof sketch

By Le Cam's first lemma, $\mathbb{E}[V] = 1$ implies $Q_n \lhd P_n$ and uniform integrability of $dQ_n/dP_n$ under $P_n$, together with vanishing singular parts $Q_n(\{dP_n/dQ_n = 0\}) \to 0$. For any bounded continuous function $g : \mathbb{R}^k \to \mathbb{R}$ and truncation level $M > 0$, set $\psi_M(v) = \min(v, M)$. Then

$$
\int g(X_n)\,dQ_n = \int g(X_n)\,\psi_M\!\left(\frac{dQ_n}{dP_n}\right) dP_n + R_{n, M},
$$

where $|R_{n, M}| \le \|g\|_\infty \bigl(Q_n(\{dP_n/dQ_n = 0\}) + \int_{\{dQ_n/dP_n > M\}} (dQ_n/dP_n)\,dP_n\bigr)$. As $n \to \infty$, the first term converges to $\mathbb{E}[g(X)\min(V, M)]$ by continuous mapping, while $\limsup_{n \to \infty} |R_{n, M}| \le \|g\|_\infty (1 - \mathbb{E}[\min(V, M)]) \to 0$ as $M \to \infty$ by monotone convergence and $\mathbb{E}[V] = 1$. Thus $\int g(X_n)\,dQ_n \to \mathbb{E}[g(X) V] = \int g\,dL$. For the Gaussian specialization, computing the characteristic function $\mathbb{E}[e^{i t^\top X + \Lambda}]$ for $(X, \Lambda)$ jointly normal with $\Lambda \sim N(-\sigma^2/2, \sigma^2)$ and $\operatorname{Cov}(X, \Lambda) = \tau$ gives $\exp(i t^\top (\mu + \tau) - \frac{1}{2} t^\top \Sigma t)$.

## Background

- [Le Cam's third lemma](../../contiguity-and-le-cam-s-lemmas/tendsto-in-distribution-with-density-exp.md): the one-dimensional specialization to the central sequence $S_n$ itself.

## Depends on

- [Contiguity of sequences of measures](../../contiguity-and-le-cam-s-lemmas/is-contiguous.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)

## Proof depends on

- [Le Cam's first lemma (general contiguity characterization)](le-cam-first-lemma-general.md)
- [Exponential tilting of a centered Gaussian](../../contiguity-and-le-cam-s-lemmas/gaussian-real-with-density-exp.md)

## Sources

- L. Le Cam, "Locally asymptotically normal families of distributions", *University of California Publications in Statistics* 3 (1960), 37–98.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 6.6 and Example 6.7, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, Corollary 12.3.2, [DOI:10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X).
