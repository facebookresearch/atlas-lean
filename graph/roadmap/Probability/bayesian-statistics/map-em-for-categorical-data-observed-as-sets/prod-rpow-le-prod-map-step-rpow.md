# The M-step maximizes the expected complete-data posterior kernel

Let $S_1, \dots, S_N$ be
finite sets of categories, $\pi$ nonnegative weights with $\sum_{j \in S_i} \pi_j > 0$ for every
observation $i$, and $c$ nonnegative pseudo-counts with $N + \sum_j c_j > 0$. Write
$E_j = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ for the expected counts and
$\pi'_j = (E_j + c_j) / (N + \sum_{j'} c_{j'})$ for the M-step. Then for every probability vector
$q$ (nonnegative entries summing to $1$),

$$\prod_j q_j^{E_j + c_j} \le \prod_j (\pi'_j)^{E_j + c_j}.$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", posterior display before the E-step and M-step display.
