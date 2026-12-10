# OGP barrier for classical local algorithms and factors of i.i.d.

Any classical $r$-local algorithm (or factor of i.i.d.) on sparse random graphs or hypergraphs exhibiting the overlap-gap property is strictly bounded away from the optimal cut or independent-set density, paralleling the low-depth QAOA obstruction.

Let $G_N$ be a sparse random $D$-regular graph or $q$-uniform hypergraph on $N$ vertices ($D \ge 3$). A **classical $r$-local randomized algorithm** assigns each vertex $v \in V(G_N)$ an i.i.d. label $\omega_v \sim \mathrm{Unif}[0, 1]$ and outputs a spin $z_v = f(B_r(v; G_N, \omega)) \in \{-1, +1\}$ determined purely by the labeled radius-$r$ neighborhood of $v$ (its infinite-tree limit is a **factor of i.i.d.** on the $D$-regular tree).

1. (Max independent set OGP barrier) On random $D$-regular graphs with $D$ sufficiently large, Gamarnik and Sudan (2017) proved that every factor-of-i.i.d. independent set has density at most $(\frac{1}{2} + \frac{1}{2\sqrt{2}} + o_D(1)) \cdot \frac{2\log D}{D}$, and Rahman and Virág (2017) sharpened this via multi-overlap gaps to $(1 + o_D(1)) \frac{\log D}{D}$, a strict factor $1/2$ below the true maximum independent-set density $(2 - o_D(1)) \frac{\log D}{D}$.
2. (MaxCut and $q$-spin hypergraph barrier) Whenever the $q$-uniform random hypergraph MaxCut model ($q \ge 4$ even, large $D$) satisfies the ensemble OGP at threshold $\mu < E_*$, every fixed-radius $r$-local classical algorithm ($r \ge 1$ fixed as $N \to \infty$) achieves objective value at most $\mu + o_N(1)$ asymptotically almost surely.

## Proof sketch

For $r$-local algorithms, two vertices at graph distance exceeding $2r$ have independent outputs, ensuring $O(D^{2r}/N)$ variance concentration and continuous overlap interpolation along an edge-resampling sequence connecting independent copies of $G_N$. Assuming the algorithm beats the OGP threshold $\mu$ produces a tuple of high-value solutions whose pairwise overlaps fall inside the forbidden OGP gap, a contradiction.

## Depends on

- [Overlap-gap property (OGP) and symmetric m-OGP for random spin models](overlap-gap-property-for-random-spin-models.md)
- [Existence of the overlap-gap property in even p-spin models](multi-ogp-in-even-p-spin-models.md)
- [Weight of a cut](../../../../ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/cut-weight.md)

## Proof depends on

- [Overlap-gap property (OGP) and symmetric m-OGP for random spin models](overlap-gap-property-for-random-spin-models.md)
- [Existence of the overlap-gap property in even p-spin models](multi-ogp-in-even-p-spin-models.md)

## Sources

- D. Gamarnik and M. Sudan, *Limits of local algorithms over sparse random graphs*, Annals of Probability 45(4) (2017), 2353–2376, Theorem 2.5, [DOI:10.1214/16-AOP1114](https://doi.org/10.1214/16-AOP1114).
- M. Rahman and B. Virág, *Local algorithms for independent sets are half-optimal*, Annals of Probability 45(3) (2017), 1543–1577, Theorem 1.1, [DOI:10.1214/16-AOP1094](https://doi.org/10.1214/16-AOP1094).
- W.-K. Chen, D. Gamarnik, D. Panchenko, and M. Rahman, *Suboptimality of local algorithms for a class of max-cut problems*, Annals of Probability 47(3) (2019), 1587–1618, Theorem 2.5, [DOI:10.1214/18-AOP1291](https://doi.org/10.1214/18-AOP1291).
