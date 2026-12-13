# The paired-contrast e-process is a test supermartingale under the null

Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let real random variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable.
Suppose that for every $i$ the contrast $A_{i+1} - B_{i+1}$ is conditionally sub-Gaussian given
$\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1})}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1})} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost
surely, for every real $s$. Then for every real $\lambda$ the two-sided paired-contrast
e-process

$$E_n = \cosh\left(\lambda \sum_{i=1}^{n} (A_i - B_i)\right) \exp\left(-\frac{c \lambda^2 n}{2}
\right)$$

is a test supermartingale: a nonnegative supermartingale with respect to $(\mathcal F_n)$ with
$\mathbb E[E_0] \le 1$.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991, https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf, Section 2, the paragraph after Definition 1, p. 1059 (states that $\exp\{\lambda S_t - \psi(\lambda) V_t\}$ is a supermartingale for every real $\lambda$ under a conditional bound on the moment-generating function of the centred increments); the source does not state this two-sided process.
