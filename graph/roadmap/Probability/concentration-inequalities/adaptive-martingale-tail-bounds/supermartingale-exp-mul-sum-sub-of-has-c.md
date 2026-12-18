# Exponential supermartingale for conditionally sub-Gaussian increments

Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure, and let $X_0, X_1, \dots$ be real random variables with each $X_n$ strongly
$\mathcal F_n$-measurable. Suppose that for every $i$, $X_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s X_{i+1}}$ is integrable and
$\mathbb E[e^{s X_{i+1}} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost surely, for every
real $s$. Let $S_n = X_1 + \dots + X_n$ ($S_0 = 0$). Then for every real $\lambda$ the
process

$$M_n = \exp\left(\lambda S_n - \frac{c \lambda^2 n}{2}\right)$$

is a supermartingale with respect to $(\mathcal F_n)$. The variable $X_0$ plays no role beyond its
measurability.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991, https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf, Section 2, the paragraph after Definition 1, p. 1059 (states that $\exp\{\lambda S_t - \psi(\lambda) V_t\}$ is a supermartingale for every real $\lambda$ when $\mathbb E_{t-1} e^{\lambda (X_t - \mathbb E_{t-1} X_t)} \le e^{\psi(\lambda) \sigma_t^2}$ for all $t \ge 1$ and real $\lambda$, with $S_t = \sum_{i=1}^{t} (X_i - \mathbb E_{i-1} X_i)$ and $V_t = \sum_{i=1}^{t} \sigma_i^2$); here $\psi(\lambda) = \lambda^2/2$ and $\sigma_t^2 = c$.
