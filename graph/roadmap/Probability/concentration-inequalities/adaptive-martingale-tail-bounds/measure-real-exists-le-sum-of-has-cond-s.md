# Time-uniform linear boundary for conditionally sub-Gaussian increments

Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let $X_0, X_1, \dots$ be real random variables with each $X_n$ strongly
$\mathcal F_n$-measurable. Suppose that for every $i$, $X_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s X_{i+1}}$ is integrable and
$\mathbb E[e^{s X_{i+1}} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost surely, for every
real $s$. Let $S_n = X_1 + \dots + X_n$ ($S_0 = 0$). Then for every $\lambda > 0$ and every
$\alpha > 0$,

$$P\left(\exists n \in \mathbb N,\ \frac{\lambda c n}{2} + \frac{\log(1/\alpha)}{\lambda} \le S_n
\right) \le \alpha.$$

The variable $X_0$ plays no role beyond its measurability.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991, https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf, Section 2, Lemma 1, equation (2.5), p. 1061, with Definition 2, equation (2.4), p. 1060 (states that $u(v) = \log(l_0/\alpha)/\lambda + \psi(\lambda) v/\lambda$ is a sub-$\psi$ uniform boundary with crossing probability $\alpha$, that is $P(\exists t \ge 1 : S_t \ge u(V_t)) \le \alpha$, for $\lambda \in [0, \lambda_{\max})$ and $\alpha \in (0, 1)$); here $\psi(\lambda) = \lambda^2/2$, $l_0 = 1$ and $V_t = c t$.
