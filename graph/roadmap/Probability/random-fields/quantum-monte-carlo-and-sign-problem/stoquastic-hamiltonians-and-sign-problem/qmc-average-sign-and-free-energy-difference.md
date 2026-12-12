# QMC average sign and bosonic free-energy difference

Reweighting a signed QMC configuration sum by $|w(c)|$ yields the exact identity $\langle S \rangle = Z / Z_{\mathrm{bos}} = \exp(-\beta N \Delta f)$, proving that any positive free-energy gap $\Delta f = f - f_{\mathrm{bos}} > 0$ drives exponential decay of the average sign.

Let $Z = \sum_{c \in \mathcal{C}} w(c) > 0$ be a real-valued worldline or SSE configuration representation of the quantum partition function $Z(\beta) = \operatorname{Tr}(e^{-\beta H})$ for an $N$-spin system at inverse temperature $\beta > 0$, where $w(c) \in \mathbb{R}$ may take negative values. Define the **absolute-value (bosonic) reference ensemble** by

$$
Z_{\mathrm{bos}} := \sum_{c \in \mathcal{C}} |w(c)| > 0, \qquad p_{\mathrm{bos}}(c) := \frac{|w(c)|}{Z_{\mathrm{bos}}}, \qquad s(c) := \operatorname{sgn}(w(c)) \in \{-1, 0, +1\}.
$$

Let $f(\beta) := -\frac{1}{\beta N} \log Z(\beta)$ and $f_{\mathrm{bos}}(\beta) := -\frac{1}{\beta N} \log Z_{\mathrm{bos}}(\beta)$ be the physical and bosonic free-energy densities, and $\Delta f := f(\beta) - f_{\mathrm{bos}}(\beta)$. Then $Z(\beta) \le Z_{\mathrm{bos}}(\beta)$, so $\Delta f \ge 0$, and the **average sign** $\langle S \rangle := \mathbb{E}_{p_{\mathrm{bos}}}[s(C)]$ satisfies

$$
\langle S \rangle = \frac{Z(\beta)}{Z_{\mathrm{bos}}(\beta)} = \exp\bigl(-\beta N \Delta f\bigr) \in (0, 1].
$$

## Depends on

- [Finite-dimensional quantum partition function and thermal expectations](../qmc-worldline-and-projector-algorithms/quantum-partition-function-and-thermal-expectations.md)
- [Continuous-time worldline Dyson expansion](../qmc-worldline-and-projector-algorithms/continuous-time-worldline-dyson-expansion.md)
- [Stochastic series expansion (SSE) representation](../qmc-worldline-and-projector-algorithms/stochastic-series-expansion-representation.md)

## Proof depends on

- [Finite-dimensional quantum partition function and thermal expectations](../qmc-worldline-and-projector-algorithms/quantum-partition-function-and-thermal-expectations.md)
- [Continuous-time worldline Dyson expansion](../qmc-worldline-and-projector-algorithms/continuous-time-worldline-dyson-expansion.md)
- [Stochastic series expansion (SSE) representation](../qmc-worldline-and-projector-algorithms/stochastic-series-expansion-representation.md)

## Sources

- M. Troyer and U.-J. Wiese, *Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations*, Physical Review Letters 94(17) (2005), 170201, Eqs. (6)–(7), [DOI:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201), [arXiv:cond-mat/0408370](https://arxiv.org/abs/cond-mat/0408370).
