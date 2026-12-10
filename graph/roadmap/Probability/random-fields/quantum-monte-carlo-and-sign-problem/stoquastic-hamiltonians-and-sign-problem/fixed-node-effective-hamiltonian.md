# Lattice fixed-node effective Hamiltonian for QMC

Given a real trial wavefunction $\psi_T$, the lattice fixed-node effective Hamiltonian removes (at $\gamma = 0$) or sign-flips (at $\gamma > 0$) every sign-violating off-diagonal entry ($\psi_T(x) H_{xy} \psi_T(y) > 0$) and adds a compensating diagonal potential to restore stoquasticity.

Let $H$ be a real symmetric Hamiltonian on a finite-dimensional Hilbert space $\mathcal{H} \cong \mathbb{R}^\Omega$ in an orthonormal basis $\{|x\rangle : x \in \Omega\}$, and let $\psi_T \in \mathbb{R}^\Omega$ be a real trial wavefunction with $\psi_T(x) \ne 0$ for all $x \in \Omega$ (or restricted to $\Omega_+ = \{x : \psi_T(x) \ne 0\}$). For every pair $x \ne y$ in $\Omega_+$, define the **sign-violation indicator**

$$
s_{xy}(\psi_T) := \psi_T(x) \, H_{xy} \, \psi_T(y).
$$

Pairs with $s_{xy} > 0$ are the **sign-flip (nodal-crossing) off-diagonal elements**. Define the **sign-flip potential** $v_{\mathrm{sf}}(x) := \sum_{y \in \Omega_+ : \, s_{xy} > 0} H_{xy} \frac{\psi_T(y)}{\psi_T(x)} \ge 0$ (strictly well-defined since $\psi_T(x) \ne 0$). For parameter $\gamma \ge 0$ (canonically $\gamma = 0$), the **lattice fixed-node effective Hamiltonian** $H_{\mathrm{FN}}(\psi_T)$ is the real symmetric matrix on $\Omega_+$ with entries

$$
\bigl(H_{\mathrm{FN}}\bigr)_{xy} := \begin{cases} H_{xx} + (1 + \gamma) v_{\mathrm{sf}}(x), & x = y, \\ H_{xy}, & x \ne y \text{ and } s_{xy} \le 0, \\ -\gamma H_{xy}, & x \ne y \text{ and } s_{xy} > 0. \end{cases}
$$

After conjugating by the diagonal sign matrix $D_{xx} = \operatorname{sgn}(\psi_T(x))$, every off-diagonal entry of $D H_{\mathrm{FN}} D$ is nonpositive, so $D H_{\mathrm{FN}} D$ is stoquastic and sign-free in QMC.

## Depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [Importance-sampled diffusion Monte Carlo transformation](../qmc-worldline-and-projector-algorithms/importance-sampled-diffusion-monte-carlo.md)

## Proof depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [Importance-sampled diffusion Monte Carlo transformation](../qmc-worldline-and-projector-algorithms/importance-sampled-diffusion-monte-carlo.md)

## Sources

- D. F. B. ten Haaf, H. J. M. van Bemmel, J. M. J. van Leeuwen, W. van Saarloos, and D. M. Ceperley, *Proof for an upper bound in fixed-node Monte Carlo for lattice fermions*, Physical Review B 51(19) (1995), 13039–13045, §II, [DOI:10.1103/PhysRevB.51.13039](https://doi.org/10.1103/PhysRevB.51.13039).
- F. Becca and S. Sorella, *Quantum Monte Carlo Approaches for Correlated Systems*, Cambridge University Press (2017), Chapter 9, §9.3, [DOI:10.1017/9781316417041](https://doi.org/10.1017/9781316417041).
