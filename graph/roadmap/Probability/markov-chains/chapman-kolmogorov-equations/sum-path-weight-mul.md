# Path sums are computed by the forward vector

For a finite set of states $S$, initial
weights $\mu$, step weights $K_t$ in a commutative semiring, $n \in \mathbb{N}$ and any
$g : S \to R$,

$$\sum_{x \in S^{n+1}} \mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1})\, g(x_n)
  = \sum_{s \in S} \alpha_n(s)\, g(s),$$

where $\alpha$ is the forward vector of $\mu$ and $K$.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3 (the weighted enumeration of mosaics, Eq. (3), computed over increasing prefixes).
