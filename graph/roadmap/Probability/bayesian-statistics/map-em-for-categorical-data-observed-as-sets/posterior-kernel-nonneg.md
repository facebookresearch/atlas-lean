# The observed-data posterior kernel is nonnegative

For finite sets $S_1, \dots, S_N$ of
categories, real pseudo-counts $c$ and real weights $\pi$ with $\pi_j \ge 0$ for every category
$j$, the kernel $K(\pi) = (\prod_i \sum_{j \in S_i} \pi_j) \prod_j \pi_j^{c_j}$ satisfies
$K(\pi) \ge 0$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", Eq. 2 with the density display after it.
