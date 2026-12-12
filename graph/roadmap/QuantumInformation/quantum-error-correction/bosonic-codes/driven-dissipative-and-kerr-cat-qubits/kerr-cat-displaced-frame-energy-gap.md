# Kerr-cat displaced-frame Hamiltonian and large-amplitude energy gap

Conjugating $-H_K = K(a^{\dagger 2} - \alpha^{*2})(a^2 - \alpha^2)$ by the Weyl displacement $D(\alpha)$ yields $K(4|\alpha|^2 a^\dagger a + 2(\alpha a^{\dagger 2} a + \alpha^* a^\dagger a^2) + a^{\dagger 2} a^2)$, and the cat manifold is separated from the rest of the spectrum by an energy gap of approximately $4K|\alpha|^2$ for large $|\alpha|$.

Let $K > 0$, $\alpha \in \mathbb{C} \setminus \{0\}$, and let $H_K = -K(a^{\dagger 2} - \alpha^{*2})(a^2 - \alpha^2)$ be the Kerr-cat Hamiltonian on $\ell^2(\mathbb{N})$. Let $D(\alpha) = \exp(\alpha a^\dagger - \alpha^* a)$ be the unitary Weyl displacement operator.

**(Theorem, Puri–Boutin–Blais 2017, Methods, Eqs. (10)–(12); Puri et al. 2020, Fig. 1B; Grimm et al. 2020.)**

**(1) Exact displaced-frame identity.** Using $D(\alpha)^\dagger a D(\alpha) = a + \alpha$ and $D(\alpha)^\dagger a^\dagger D(\alpha) = a^\dagger + \alpha^*$, the displaced positive Kerr-cat Hamiltonian satisfies the exact algebraic identity

$$
D(\alpha)^\dagger (-H_K) D(\alpha) = K\Bigl(4|\alpha|^2\, a^\dagger a + 2\alpha\, a^{\dagger 2} a + 2\alpha^*\, a^\dagger a^2 + a^{\dagger 2} a^2\Bigr).
$$

Equivalently, in each of the two potential wells centered at $\pm\alpha$ in phase space, the leading quadratic confinement around the displaced vacuum $D(\pm\alpha)|0\rangle = |\pm\alpha\rangle$ is a harmonic oscillator of frequency $4 K |\alpha|^2$.

**(2) Large-amplitude spectral gap.** Let $\Delta_{\mathrm{gap}}(\alpha) := \inf\bigl(\operatorname{spec}(-H_K) \setminus \{0\}\bigr) > 0$ denote the energy gap between the two-fold degenerate cat manifold $\mathcal{C}_\alpha = \ker(-H_K)$ and the first excited eigenstates of $-H_K$. Then

$$
\Delta_{\mathrm{gap}}(\alpha) \approx 4 K |\alpha|^2 \qquad (|\alpha| \text{ large}),
$$

so the spectral gap protecting the cat manifold grows linearly with the mean photon number $|\alpha|^2$ (Puri et al. 2020, Fig. 1B; Grimm et al. 2020: $E_{\mathrm{gap}} / \hbar \approx 4 K \bar{n}$).

## Proof sketch

Because $D(\alpha)^\dagger (a^2 - \alpha^2) D(\alpha) = (a + \alpha)^2 - \alpha^2 = 2\alpha a + a^2$ and its adjoint is $2\alpha^* a^\dagger + a^{\dagger 2}$, multiplying the two factors yields

$$
(2\alpha^* a^\dagger + a^{\dagger 2})(2\alpha a + a^2) = 4|\alpha|^2 a^\dagger a + 2\alpha^* a^\dagger a^2 + 2\alpha a^{\dagger 2} a + a^{\dagger 2} a^2,
$$

which is explicitly Hermitian, with leading harmonic term $4 K |\alpha|^2 a^\dagger a$ opening the $4 K |\alpha|^2$ gap at large $|\alpha|$.

## Depends on

- [Kerr-cat Hamiltonian and exact two-fold degenerate cat manifold](kerr-cat-hamiltonian-and-degenerate-ground-manifold.md)
- [Weyl displacement operators and phase-space commutation relations](../weyl-displacement-operators-and-phase-space-commutation.md)

## Proof depends on

- [Kerr-cat Hamiltonian and exact two-fold degenerate cat manifold](kerr-cat-hamiltonian-and-degenerate-ground-manifold.md)
- [Weyl displacement operators and phase-space commutation relations](../weyl-displacement-operators-and-phase-space-commutation.md)

## Sources

- S. Puri, S. Boutin and A. Blais, *Engineering the quantum states of light in a Kerr-nonlinear resonator by two-photon driving*, npj Quantum Inf. 3 (2017), 18, Methods, Eqs. (10)–(12). [https://doi.org/10.1038/s41534-017-0019-1](https://doi.org/10.1038/s41534-017-0019-1)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901, Results and Fig. 1B. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901)
- A. Grimm et al., *Stabilization and operation of a Kerr-cat qubit*, Nature 584 (2020), 205–209. [https://doi.org/10.1038/s41586-020-2587-z](https://doi.org/10.1038/s41586-020-2587-z)
