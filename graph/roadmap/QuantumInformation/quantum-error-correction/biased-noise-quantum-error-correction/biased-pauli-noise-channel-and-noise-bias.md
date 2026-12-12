# Biased Pauli noise channel and noise bias parameter

A single-qubit $Z$-biased Pauli noise channel applies $X$, $Y$, and $Z$ errors with probabilities $p_X, p_Y, p_Z \ge 0$ summing to $p \in [0, 1]$ and quantifies asymmetry by the noise bias $\eta = p_Z / (p_X + p_Y)$ (with $\eta = \infty$ for pure dephasing and $\eta = 1/2$ for depolarizing noise).

Let $p_X, p_Y, p_Z \ge 0$ satisfy $p := p_X + p_Y + p_Z \in [0, 1]$.

**(1) Biased Pauli channel.** The single-qubit *Pauli noise channel* with error rates $(p_X, p_Y, p_Z)$ is the CPTP map $\mathcal{E}_{p_X, p_Y, p_Z} : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ defined by

$$
\mathcal{E}_{p_X, p_Y, p_Z}(\rho) = (1 - p)\rho + p_X X\rho X + p_Y Y\rho Y + p_Z Z\rho Z.
$$

**(2) Noise-bias parameter.** When $p_X + p_Y > 0$, the *$Z$-noise bias* is the dimensionless ratio

$$
\eta := \frac{p_Z}{p_X + p_Y} \in [0, \infty),
$$

with the convention $\eta = \infty$ when $p_Z > 0$ and $p_X = p_Y = 0$ (*pure dephasing*). Under the symmetric low-rate convention $p_X = p_Y$, the individual Pauli rates are uniquely parameterized by $(p, \eta)$ via

$$
p_Z = \frac{\eta}{\eta + 1}\, p, \qquad p_X = p_Y = \frac{1}{2(\eta + 1)}\, p.
$$

Thus isotropic depolarizing noise corresponds to $\eta = \frac{1}{2}$ ($p_X = p_Y = p_Z = p/3$), whereas strongly $Z$-biased platforms operate at large bias such as $10 \lesssim \eta \lesssim 1000$ (Bonilla Ataides et al. 2021, Results; Tuckett, Bartlett and Flammia note that there are several different conventions for the definition of bias).

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Proof depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Sources

- D. K. Tuckett, S. D. Bartlett and S. T. Flammia, *Ultrahigh Error Threshold for Surface Codes with Biased Noise*, Phys. Rev. Lett. 120 (2018), 050505, main text. [https://doi.org/10.1103/PhysRevLett.120.050505](https://doi.org/10.1103/PhysRevLett.120.050505)
- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)
