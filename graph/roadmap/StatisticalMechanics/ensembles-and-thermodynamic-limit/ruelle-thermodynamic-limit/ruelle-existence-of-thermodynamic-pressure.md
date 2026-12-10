# Ruelle's theorem on existence of thermodynamic pressure

For any stable and tempered pair potential on $\mathbb{R}^d$, the finite-volume grand-canonical pressure converges along every Van Hove sequence to a finite, shape-independent thermodynamic pressure $p(\beta, \mu)$.

Let $d \ge 1$ and let $\Phi : \mathbb{R}^d \to (-\infty, +\infty]$ be an even measurable pair potential that is stable (with constant $B \ge 0$) and tempered (there exist $R_0 > 0$, $C \ge 0$, $\lambda > d$ with $\Phi(x) \le C |x|^{-\lambda}$ for $|x| \ge R_0$). Fix $\beta > 0$ and $\mu \in \mathbb{R}$, and write $z = e^{\beta \mu} > 0$ (in configurational units).

**Theorem (Ruelle).**

1. For every Van Hove sequence $(\Lambda_n)_{n \ge 1}$ of bounded measurable domains in $\mathbb{R}^d$, the infinite-volume grand-canonical pressure

$$
p(\beta, \mu) = \lim_{n \to \infty} \frac{1}{\beta |\Lambda_n|} \log \Xi_{\Lambda_n}(\beta, e^{\beta \mu})
$$

exists as a finite real number and is independent of the choice of Van Hove sequence $(\Lambda_n)$.

2. The thermodynamic pressure satisfies the universal stability bounds

$$
0 \le \beta p(\beta, \mu) \le e^{\beta(\mu + B)}.
$$

The proof establishes almost-superadditivity of $\log \Xi_\Lambda$ across disjoint boxes separated by corridors of width $R \ge R_0$ (bounding inter-box repulsion via temperedness), extracts the limit along a dyadic sequence of cubes, and transfers it to general Van Hove domains via interior and exterior cube packings.

## Depends on

- [Continuum grand-canonical partition function and grand potential](../ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): finite-volume grand-canonical partition function $\Xi_\Lambda$ and pressure $p_\Lambda$
- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md): stability ($B \ge 0$) and temperedness ($R_0, C, \lambda > d$) of $\Phi$
- [Van Hove convergence of bounded domains](van-hove-convergence-of-domains.md): Van Hove convergence of domains $\Lambda_n$

## Proof depends on

- [Continuum grand-canonical partition function and grand potential](../ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): stability upper bound $\Xi_\Lambda \le \exp(z |\Lambda| e^{\beta B})$
- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md): inter-box interaction bound from temperedness
- [Van Hove convergence of bounded domains](van-hove-convergence-of-domains.md): packing and covering of Van Hove domains by separated cubes
- [Pressure from independent copies](../../spin-models/pressure-of-the-ising-model/pressure.md): subadditivity/superadditivity Fekete limit paradigm for log-partition sequences

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 3, Theorem 3.3.12 and Proposition 3.3.7, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- D. Ruelle, "Classical statistical mechanics of a system of particles", *Helvetica Physica Acta* 36 (1963), 183–197, [doi:10.5169/seals-113366](https://doi.org/10.5169/seals-113366).
