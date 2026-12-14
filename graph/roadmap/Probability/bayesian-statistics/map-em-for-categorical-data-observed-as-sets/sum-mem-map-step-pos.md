# The M-step keeps every observed set of positive mass

Let $N$ be a nonnegative integer and $S_1, \dots, S_N$ subsets of a finite category set $J$.
Let $\pi_j$ and $c_j$ be nonnegative real weights and pseudo-counts, respectively, for each $j \in J$.
Suppose $\sum_{j \in S_i} \pi_j > 0$ for every observation $i$. When there is an observation $i$,
we have $N > 0$ and the M-step denominator is positive. In this case the M-step is

$$\pi'_j = \frac{E_j + c_j}{N + \sum_{k \in J} c_k}, \qquad E_j = \sum_{i=1}^N \frac{\pi_j \mathbf 1[j \in S_i]}{\sum_{k \in S_i} \pi_k}.$$

Then $\sum_{j \in S_i} \pi'_j > 0$ for every observation $i$. When $N = 0$ there is no observation
to check.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", M-step display.
