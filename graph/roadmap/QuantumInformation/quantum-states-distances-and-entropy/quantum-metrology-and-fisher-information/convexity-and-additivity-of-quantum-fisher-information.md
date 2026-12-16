# Additivity of quantum Fisher information on tensor products

Quantum Fisher information is additive on independent tensor-product families: $F_Q(\rho_\theta \otimes \sigma_\theta) = F_Q(\rho_\theta) + F_Q(\sigma_\theta)$.

Let $\mathcal{H}_1, \mathcal{H}_2$ be positive finite-dimensional complex Hilbert spaces and let $\rho_\theta$ on $\mathcal{H}_1$ and $\sigma_\theta$ on $\mathcal{H}_2$ be $C^1$ one-parameter families of density operators on an open interval $I \subseteq \mathbb{R}$.

$L_{\rho_\theta \otimes \sigma_\theta} = L_{\rho_\theta} \otimes I + I \otimes L_{\sigma_\theta}$, and therefore

$$
F_Q(\rho_\theta \otimes \sigma_\theta) = F_Q(\rho_\theta) + F_Q(\sigma_\theta).
$$

In particular, $F_Q(\rho_\theta^{\otimes N}) = N\, F_Q(\rho_\theta)$ for every integer $N \ge 1$.

## Proof sketch

Check directly that $L_{\rho_\theta} \otimes I + I \otimes L_{\sigma_\theta}$ solves the SLD Lyapunov equation for $\rho_\theta \otimes \sigma_\theta$, and use $\operatorname{Tr}(\rho_\theta L_{\rho_\theta}) = \partial_\theta \operatorname{Tr}(\rho_\theta) = 0$ for the cross terms.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)

## Proof depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)

## Sources

- A. Fujiwara, *Quantum channel identification problem*, Phys. Rev. A 63 (2001), 042304, Section II. <https://doi.org/10.1103/PhysRevA.63.042304>
- G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Section III. <https://doi.org/10.1103/PhysRevA.87.032324>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Section 4.2 (numbered as in arXiv:1405.4878v4). <https://doi.org/10.1088/1751-8113/47/42/424006>
