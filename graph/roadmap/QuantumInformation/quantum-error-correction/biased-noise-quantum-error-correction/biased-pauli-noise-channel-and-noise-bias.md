# Biased Pauli noise channel and noise bias parameter

A single-qubit $Z$-biased Pauli noise channel applies $X$, $Y$, and $Z$ errors with probabilities $p_X, p_Y, p_Z \ge 0$ summing to $p \in [0, 1]$; for $p > 0$, noise asymmetry is measured by $\eta = p_Z / (p_X + p_Y)$ ($\eta = 1/2$ for depolarizing noise, $\eta = \infty$ for pure dephasing), while $\eta$ is undefined at $p = 0$.

Let $p_X, p_Y, p_Z \ge 0$ satisfy $p := p_X + p_Y + p_Z \in [0, 1]$.

**(1) Biased Pauli channel.** The single-qubit *Pauli noise channel* with error rates $(p_X, p_Y, p_Z)$ is the CPTP map $\mathcal{E}_{p_X, p_Y, p_Z} : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ defined by

$$
\mathcal{E}_{p_X, p_Y, p_Z}(\rho) = (1 - p)\rho + p_X X\rho X + p_Y Y\rho Y + p_Z Z\rho Z.
$$

**(2) Noise-bias parameter.** Assume $p > 0$ (at $p = 0$ the ratio $p_Z / (p_X + p_Y)$ is indeterminate $0/0$ and the bias is left undefined). When $p_X + p_Y > 0$, the *$Z$-noise bias* is the dimensionless ratio

$$
\eta := \frac{p_Z}{p_X + p_Y} \in [0, \infty),
$$

with the extended value $\eta = \infty$ for *pure dephasing* ($p_Z = p > 0$, $p_X = p_Y = 0$). Under the symmetric low-rate convention $p_X = p_Y$ and finite $\eta \in [0, \infty)$, the individual Pauli rates are uniquely parameterized by $(p, \eta)$ via

$$
p_Z = \frac{\eta}{\eta + 1}\, p, \qquad p_X = p_Y = \frac{1}{2(\eta + 1)}\, p,
$$

with the pure-dephasing channel $(p_X, p_Y, p_Z) = (0, 0, p)$ recovered in the limit $\eta \to \infty$. Isotropic depolarizing noise corresponds to $\eta = \frac{1}{2}$ ($p_X = p_Y = p_Z = p/3$), whereas strongly $Z$-biased hardware typically exhibits $10 \lesssim \eta \lesssim 1000$ (Bonilla Ataides et al. 2021, Results; see Tuckett, Bartlett, and Flammia 2018, p. 2, who compare alternative bias normalizations used across the literature).

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Proof depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Sources

- D. K. Tuckett, S. D. Bartlett and S. T. Flammia, *Ultrahigh Error Threshold for Surface Codes with Biased Noise*, Phys. Rev. Lett. 120 (2018), 050505 (`arXiv:1708.08474v3`), p. 2. [https://doi.org/10.1103/PhysRevLett.120.050505](https://doi.org/10.1103/PhysRevLett.120.050505), [https://arxiv.org/abs/1708.08474v3](https://arxiv.org/abs/1708.08474v3)
- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172 (`arXiv:2009.07851v3`), Results. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1), [https://arxiv.org/abs/2009.07851v3](https://arxiv.org/abs/2009.07851v3)
