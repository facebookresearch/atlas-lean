# Existence of the overlap-gap property in even p-spin models

For every even $q \ge 4$, the pure $q$-spin Ising glass Hamiltonian exhibits the two-replica and ensemble two-replica overlap-gap property strictly below the Parisi ground-state energy, establishing a topological clustering barrier in its near-optimal solution landscape.

Let $q \ge 4$ be an even integer and let $H_{N, q}(z) = \frac{1}{N^{(q-1)/2}} \sum_{i_1, \dots, i_q = 1}^N g_{i_1 \cdots i_q} z_{i_1} \cdots z_{i_q}$ be the pure $q$-spin Ising spin glass on $z \in \{-1, +1\}^N$ with i.i.d. standard Gaussian couplings $g_{i_1 \cdots i_q} \sim \mathcal{N}(0, 1)$, whose ground-state energy density converges almost surely to the Parisi optimum $E_*(q) > 0$.

1. (Two-replica OGP) There exist constants $\mu < E_*(q)$, $0 < \nu_1 < \nu_2 < 1$, and $c > 0$ such that for all sufficiently large $N$,

$$
\mathbb{P}\!\left(\exists \, z, z' \in \{-1, +1\}^N : \frac{H_{N,q}(z)}{N} \ge \mu, \; \frac{H_{N,q}(z')}{N} \ge \mu, \; |R(z, z')| \in (\nu_1, \nu_2)\right) \le e^{-c N}.
$$

2. (Ensemble two-replica OGP) Likewise, along the correlated Gaussian interpolation trajectory $H_{N, q}^{(t)} = \sqrt{1 - t^2} H_{N, q}^{(0)} + t H_{N, q}^{(1)}$ ($t \in [0, 1]$), there exist $\mu < E_*(q)$, $0 < \nu_1 < \nu_2 < 1$, and $c > 0$ such that the ensemble two-replica OGP ($m = 2$, Gamarnik–Jagannath, Theorem 2.2) holds simultaneously for all pairs along the path with failure probability at most $e^{-cN}$.

## Proof sketch

Evaluate the constrained coupled free energy $F_N(\beta, \nu_1, \nu_2) = \frac{1}{N} \log \sum_{|R(z,z')| \in (\nu_1, \nu_2)} \exp(\beta(H_{N,q}(z) + H_{N,q}(z')))$ via the coupled Guerra–Talagrand interpolation bound for even $q \ge 4$. Because the $q$-spin covariance $R^q$ is strictly convex and superquadratic for $q \ge 4$, the zero-temperature limit of the constrained free energy at intermediate overlap $|R| \in (\nu_1, \nu_2)$ is strictly smaller than $2 E_*(q)$, and Gaussian concentration of the constrained maximum gives the exponential probability bound $e^{-cN}$.

## Depends on

- [Overlap-gap property (OGP) and symmetric m-OGP for random spin models](overlap-gap-property-for-random-spin-models.md)
- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)
- [Free energy of the SK model](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/free-energy.md)

## Proof depends on

- [Overlap-gap property (OGP) and symmetric m-OGP for random spin models](overlap-gap-property-for-random-spin-models.md)
- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)
- [Free energy of the SK model](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/free-energy.md)

## Sources

- W.-K. Chen, D. Gamarnik, D. Panchenko, and M. Rahman, *Suboptimality of local algorithms for a class of max-cut problems*, Annals of Probability 47(3) (2019), 1587–1618, Theorem 2.1, [DOI:10.1214/18-AOP1291](https://doi.org/10.1214/18-AOP1291).
- D. Gamarnik and A. Jagannath, *The overlap gap property and approximate message passing algorithms for $p$-spin models*, Annals of Probability 49(1) (2021), 180–205, Theorem 2.2, [DOI:10.1214/20-AOP1448](https://doi.org/10.1214/20-AOP1448).
