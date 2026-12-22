# Kerr-cat Hamiltonian and exact two-fold degenerate cat manifold

For Kerr nonlinearity $K > 0$ and drive amplitude $\alpha \in \mathbb{C} \setminus \{0\}$, the two-photon-driven Kerr Hamiltonian $H_K = -K(a^{\dagger 2} - \alpha^{*2})(a^2 - \alpha^2)$ has $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$ as its exact two-fold degenerate extremal eigenspace with eigenvalue $0$.

Let $\mathcal{H} = \ell^2(\mathbb{N})$ be a single bosonic mode with ladder operators $a, a^\dagger$ satisfying $[a, a^\dagger] = I$, let $K > 0$, and let $\alpha \in \mathbb{C} \setminus \{0\}$. Set $\varepsilon_2 = K \alpha^2$.

**(Theorem, Puri–Boutin–Blais 2017, Results, Eqs. (1)–(3); Grimm et al. 2020.)** Consider the *Kerr-cat Hamiltonian* in the rotating frame of the two-photon pump,

$$
H_K = -K a^{\dagger 2} a^2 + \varepsilon_2 a^{\dagger 2} + \varepsilon_2^* a^2 - K |\alpha|^4 = -K\bigl(a^{\dagger 2} - \alpha^{*2}\bigr)\bigl(a^2 - \alpha^2\bigr).
$$

**(1) Negative semidefiniteness and sign convention.** On the core of finite Fock superpositions (inside $\mathcal{D}(a^{\dagger 2} a^2)$), the positive operator $-H_K = K (a^2 - \alpha^2)^\dagger (a^2 - \alpha^2)$ is symmetric and satisfies $\langle \psi | (-H_K) | \psi \rangle = K \|(a^2 - \alpha^2)|\psi\rangle\|^2 \ge 0$ for every $|\psi\rangle$ in the core. Equivalently, $H_K \le 0$ has $0$ as its exact upper spectral bound (so $|\mathcal{C}_\alpha^\pm\rangle$ are exact zero-energy ground states of $-H_K$, and exact maximal-energy eigenstates of $H_K$, matching the superconducting-circuit sign convention for negative anharmonicity $-K$).

**(2) Exact two-fold degeneracy.** The zero eigenspace of $H_K$ is exactly two-dimensional and coincides with the cat code space:

$$
\ker(H_K) = \ker(a^2 - \alpha^2) = \operatorname{span}\{|\alpha\rangle, |-\alpha\rangle\} = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}.
$$

In particular, $|\mathcal{C}_\alpha^+\rangle$ and $|\mathcal{C}_\alpha^-\rangle$ are exactly degenerate for every finite $\alpha \neq 0$, with zero tunnel splitting between the even and odd parity sectors.

## Proof sketch

Expanding $-K(a^{\dagger 2} - \alpha^{*2})(a^2 - \alpha^2)$ gives $-K a^{\dagger 2} a^2 + K\alpha^2 a^{\dagger 2} + K\alpha^{*2} a^2 - K|\alpha|^4$, establishing the identity with $\varepsilon_2 = K \alpha^2$. For any $|\psi\rangle \in \mathcal{D}(a^{\dagger 2} a^2)$, $\langle\psi|(-H_K)|\psi\rangle = K\|(a^2 - \alpha^2)|\psi\rangle\|^2 \ge 0$, with equality if and only if $(a^2 - \alpha^2)|\psi\rangle = 0$. Since the physics coherent ket $|\alpha\rangle = e^{-|\alpha|^2/2}\sum_{n=0}^\infty \frac{\alpha^n}{\sqrt{n!}}|n\rangle$ (corresponding to $c_{\bar{\alpha}}$ in the linked Fock-space coherent-state page, whose coefficients carry $\bar{z}^n$) satisfies $a|\pm\alpha\rangle = \pm\alpha|\pm\alpha\rangle$, we have $(a^2 - \alpha^2)|\pm\alpha\rangle = 0$; conversely, solving the two-step Fock recurrence $\sqrt{(n+1)(n+2)}\, c_{n+2} = \alpha^2 c_n$ shows that every solution lies in $\operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$, which has dimension $2$ whenever $\alpha \neq 0$.

## Depends on

- [Bosonic cat codes and photon-number parity](../bosonic-cat-codes-and-photon-number-parity.md)
- [Occupation-number ladder relations](../../../../Physics/quantum-field-theory/free-scalar-field/occupation-ladder-relations.md)
- [Fock-space coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/fock-coherent.md)

## Proof depends on

- [Bosonic cat codes and photon-number parity](../bosonic-cat-codes-and-photon-number-parity.md)
- [Occupation-number ladder relations](../../../../Physics/quantum-field-theory/free-scalar-field/occupation-ladder-relations.md)
- [One-dimensional harmonic oscillator eigenstates are orthonormal](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)

## Sources

- S. Puri, S. Boutin and A. Blais, *Engineering the quantum states of light in a Kerr-nonlinear resonator by two-photon driving*, npj Quantum Inf. 3 (2017), 18, Results, Eqs. (1)–(3). [https://doi.org/10.1038/s41534-017-0019-1](https://doi.org/10.1038/s41534-017-0019-1)
- A. Grimm et al., *Stabilization and operation of a Kerr-cat qubit*, Nature 584 (2020), 205–209. [https://doi.org/10.1038/s41586-020-2587-z](https://doi.org/10.1038/s41586-020-2587-z)
