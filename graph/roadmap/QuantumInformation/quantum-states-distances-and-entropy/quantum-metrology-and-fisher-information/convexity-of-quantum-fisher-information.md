# Convexity of quantum Fisher information

Quantum Fisher information is convex under parameter-independent mixing.

Let $\mathcal{H}$ be a positive finite-dimensional complex Hilbert space and let $\rho_\theta^{(x)}$ ($x \in X$, $X$ finite) be $C^1$ one-parameter families of density operators on $\mathcal{H}$ over an open interval $I \subseteq \mathbb{R}$.

For every finite probability distribution $(p_x)_{x \in X}$ independent of $\theta$,

$$
F_Q\!\left(\sum_{x \in X} p_x \rho_\theta^{(x)}\right) \le \sum_{x \in X} p_x\, F_Q\bigl(\rho_\theta^{(x)}\bigr).
$$

## Proof sketch

Apply data-processing monotonicity to tracing out the classical flag register of $\sum_x p_x |x\rangle\langle x| \otimes \rho_\theta^{(x)}$, whose quantum Fisher information is $\sum_x p_x F_Q(\rho_\theta^{(x)})$.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)

## Proof depends on

- [Data-processing monotonicity of quantum Fisher information](data-processing-monotonicity-of-quantum-fisher-information.md)

## Sources

- A. Fujiwara, *Quantum channel identification problem*, Phys. Rev. A 63 (2001), 042304, Section II. <https://doi.org/10.1103/PhysRevA.63.042304>
- G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Section III. <https://doi.org/10.1103/PhysRevA.87.032324>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Section 4.2 (numbered as in arXiv:1405.4878v4). <https://doi.org/10.1088/1751-8113/47/42/424006>
