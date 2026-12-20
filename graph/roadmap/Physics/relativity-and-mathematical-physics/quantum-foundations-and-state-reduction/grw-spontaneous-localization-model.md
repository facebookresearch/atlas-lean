# Ghirardi–Rimini–Weber spontaneous localization model

**Definition (Bassi and Ghirardi, §§6.1–6.2, 6.4, 6.6).** The GRW model (a proposed modification of quantum mechanics, not an established theory) adds random Gaussian localizations of width $r_C$ at rate $\lambda$ per particle to Schrödinger evolution; the averaged state obeys a CPTP master equation suppressing macroscopic superpositions at rate $\propto N$.

Setting. Density operators are positive trace-class operators of trace one, as in the finite-dimensional case of [density matrices](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md). The system consists of $N \ge 1$ distinguishable spinless particles in $\mathbb{R}^3$, with Hilbert space $\mathcal{H} = L^2(\mathbb{R}^{3N})$, position operators $\hat{\mathbf q}_1, \dots, \hat{\mathbf q}_N$ and a self-adjoint Hamiltonian $H$. The model has two parameters, a localization width $r_C > 0$ and a localization rate $\lambda > 0$ per particle, and $\hbar$ is kept explicit. For $i \in \{1, \dots, N\}$ and $\mathbf x \in \mathbb{R}^3$ the **localization operator** is the bounded positive multiplication operator

$$
L_i(\mathbf x) = \big(\pi r_C^2\big)^{-3/4} \exp\!\Big( -\frac{|\hat{\mathbf q}_i - \mathbf x|^2}{2 r_C^2} \Big), \qquad \int_{\mathbb{R}^3} L_i(\mathbf x)^2\, d^3x = I .
$$

1. (Stochastic jump dynamics.) Between jumps the state vector evolves by $e^{-iHt/\hbar}$. For each particle $i$, jumps occur at the times of an independent Poisson process of rate $\lambda$. At a jump of particle $i$ the state $\psi$ becomes $L_i(\mathbf x)\psi / \|L_i(\mathbf x)\psi\|$, the center $\mathbf x$ being drawn with probability density $\|L_i(\mathbf x)\psi\|^2$ on $\mathbb{R}^3$, which integrates to $\|\psi\|^2 = 1$.
2. (Master equation.) The ensemble average $\rho_t = \mathbb{E}\,|\psi_t\rangle\langle\psi_t|$ satisfies

    $$
    \frac{d\rho_t}{dt} = -\frac{i}{\hbar}[H, \rho_t] + \lambda \sum_{i=1}^{N} \big( T_i(\rho_t) - \rho_t \big), \qquad T_i(\rho) = \int_{\mathbb{R}^3} L_i(\mathbf x)\, \rho\, L_i(\mathbf x)\, d^3x .
    $$

    Each $T_i$ is completely positive and trace preserving, so the generator is of Lindblad form and generates a semigroup of completely positive, trace-preserving maps.
3. (Position representation.) In the kernel $\rho(\mathbf q, \mathbf q')$ with $\mathbf q = (\mathbf q_1, \dots, \mathbf q_N)$, $T_i$ is multiplication by $\exp(-|\mathbf q_i - \mathbf q_i'|^2 / 4r_C^2)$, so the localization part of the master equation is

    $$
    \frac{\partial \rho}{\partial t}(\mathbf q, \mathbf q') \Big|_{\mathrm{loc}} = -\lambda \sum_{i=1}^{N} \Big( 1 - e^{-|\mathbf q_i - \mathbf q_i'|^2 / 4 r_C^2} \Big)\, \rho(\mathbf q, \mathbf q') .
    $$

4. (Amplification.) For configurations displaced rigidly, $\mathbf q_i' = \mathbf q_i + \mathbf d$ for all $i$, the damping rate is $N\lambda\big(1 - e^{-|\mathbf d|^2/4r_C^2}\big)$, which tends to $N\lambda$ when $|\mathbf d| \gg r_C$: superpositions of a body of $N$ particles at macroscopically distinct positions lose coherence $N$ times faster than those of one particle.

## Depends on

- [Density matrices and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Density matrices and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Informally uses

- [Quantum channel](../../../QuantumInformation/quantum-operations/quantum-channel.md): each $T_i$ is the infinite-dimensional analogue of a quantum channel, a completely positive trace-preserving map, on trace-class operators on $L^2(\mathbb{R}^{3N})$; the linked page treats finite-dimensional matrix algebras only.

## Remarks

Bassi and Ghirardi (§6.5) report the GRW parameter choices $r_C \approx 10^{-7}\,\mathrm{m}$ and $\lambda \approx 10^{-16}\,\mathrm{s}^{-1}$ together with the resulting spontaneous energy increase; Penrose (§29.2 (not read; unverified)) discusses GRW alongside the gravitational proposal built on [the Diósi–Penrose energy](diosi-penrose-gravitational-energy.md).

## Sources

- A. Bassi and G. C. Ghirardi, "Dynamical reduction models", *Physics Reports* 379 (2003), 257–426 ([arXiv:quant-ph/0302164v2](https://arxiv.org/abs/quant-ph/0302164v2)), §§6.1–6.2, §6.4, §6.5, and §6.6.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §29.2 (not read; unverified).
