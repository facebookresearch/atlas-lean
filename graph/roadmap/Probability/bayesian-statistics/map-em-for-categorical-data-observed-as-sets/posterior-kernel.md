# Observed-data posterior kernel

For finite sets $S_1, \dots, S_N$ of categories, real
pseudo-counts $c$ and real weights $\pi$, the observed-data posterior kernel is

$$K(\pi) = \Bigl(\prod_{i=1}^N \sum_{j \in S_i} \pi_j\Bigr) \prod_j \pi_j^{c_j},$$

with Lean's real powers `Real.rpow`; for $x \ge 0$ they satisfy $x^0 = 1$ and $0^y = 0$ for
$y \ne 0$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", Eq. 2 with the density display after it, and the display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1.
