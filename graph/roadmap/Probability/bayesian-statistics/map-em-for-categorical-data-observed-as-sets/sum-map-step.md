# The M-step is a probability vector

Let $S_1, \dots, S_N$ be finite sets of categories,
$\pi$ real weights with $\sum_{j \in S_i} \pi_j > 0$ for every observation $i$, and $c$ real
pseudo-counts with $N + \sum_j c_j > 0$. Then the M-step
$\pi'_j = (E_j + c_j) / (N + \sum_{j'} c_{j'})$ satisfies $\sum_j \pi'_j = 1$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", M-step display.
