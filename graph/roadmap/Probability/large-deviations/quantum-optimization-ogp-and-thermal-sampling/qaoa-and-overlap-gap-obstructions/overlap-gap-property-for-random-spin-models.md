# Overlap-gap property (OGP) and symmetric m-OGP for random spin models

A random spin Hamiltonian satisfies the overlap-gap property (OGP) at energy level $\mu$ if no pair (or $m$-tuple) of configurations achieving energy at least $\mu$ has normalized inner products falling inside a forbidden intermediate overlap interval $(\nu_1, \nu_2)$.

Let $(H_N)_{N \ge 1}$ be a sequence of random Hamiltonians $H_N : \{-1, +1\}^N \to \mathbb{R}$ normalized so that $\max_{z \in \{-1,+1\}^N} H_N(z) / N$ converges to a deterministic optimum $E_* \in (0, \infty)$. For two spin configurations $z, z' \in \{-1, +1\}^N$, their **normalized overlap** is $R(z, z') := \frac{1}{N} \sum_{i=1}^N z_i z'_i \in [-1, 1]$.

1. (Two-replica OGP) The family $(H_N)$ satisfies the **overlap-gap property** at threshold $\mu < E_*$ if there exist constants $0 \le \nu_1 < \nu_2 \le 1$ such that with probability tending to $1$ as $N \to \infty$ (typically $1 - e^{-cN}$), no pair $z, z' \in \{-1, +1\}^N$ satisfies simultaneously $H_N(z)/N \ge \mu$, $H_N(z')/N \ge \mu$, and $|R(z, z')| \in (\nu_1, \nu_2)$.
2. (Symmetric ensemble $m$-OGP) Fix an integer $m \ge 2$ and an interpolation family $(H_N^{(t)})_{t \in [0, 1]}$ of correlated disorder instances (e.g., Gaussian interpolation $H_N^{(t)} = \sqrt{1 - t^2} H_N^{(0)} + t H_N^{(1)}$ or edge-resampling paths). The model satisfies **symmetric ensemble $m$-OGP** with parameters $(\mu, \nu_1, \nu_2)$ ($0 \le \nu_1 < \nu_2 \le 1$) if with high probability, simultaneously over **all** $(t_1, \dots, t_m) \in [0, 1]^m$, there is no $m$-tuple $(z^{(1)}, \dots, z^{(m)}) \in (\{-1, +1\}^N)^m$ with $H_N^{(t_a)}(z^{(a)})/N \ge \mu$ for all $a \in \{1, \dots, m\}$ and $|R(z^{(a)}, z^{(b)})| \in (\nu_1, \nu_2)$ for all $1 \le a < b \le m$.

## Depends on

- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)

## Proof depends on

- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)
- [Free energy of the SK model](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/free-energy.md)

## Sources

- D. Gamarnik, *The overlap gap property: A topological barrier to optimizing over random structures*, Proceedings of the National Academy of Sciences 118(41) (2021), e2108492118, §2–§3, [DOI:10.1073/pnas.2108492118](https://doi.org/10.1073/pnas.2108492118).
- D. Gamarnik and A. Jagannath, *The overlap gap property and approximate message passing algorithms for $p$-spin models*, Annals of Probability 49(1) (2021), 180–205, Definition 3.1 (arXiv), [DOI:10.1214/20-AOP1448](https://doi.org/10.1214/20-AOP1448).
- W.-K. Chen, D. Gamarnik, D. Panchenko, and M. Rahman, *Suboptimality of local algorithms for a class of max-cut problems*, Annals of Probability 47(3) (2019), 1587–1618, §1–§2, [DOI:10.1214/18-AOP1291](https://doi.org/10.1214/18-AOP1291), [arXiv:1707.05386](https://arxiv.org/abs/1707.05386).
