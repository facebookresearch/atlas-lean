# Davies weak-coupling thermal generator

The Davies thermal generator constructs a GKLS dissipator from Bohr-frequency jump operators whose transition rates obey the KMS ratio $\gamma_a(-\omega) = e^{-\beta \omega} \gamma_a(\omega)$, satisfying exact GNS detailed balance for $\sigma_\beta = e^{-\beta H} / Z(\beta)$.

Let $H = \sum_E E \Pi_E$ be the spectral decomposition of a finite-dimensional Hermitian Hamiltonian $H$ at inverse temperature $\beta > 0$, with Gibbs state $\sigma_\beta = e^{-\beta H} / Z(\beta)$ and Bohr frequency set $\Omega_H := \{E' - E : E, E' \in \operatorname{spec}(H)\}$. Given a finite family of Hermitian system-bath coupling operators $\{A_a\}_{a \in \mathcal{A}}$, decompose each into **Bohr-frequency jump operators**

$$
A_a(\omega) := \sum_{E' - E = \omega} \Pi_E A_a \Pi_{E'} \qquad (\omega \in \Omega_H),
$$

which satisfy $[H, A_a(\omega)] = -\omega A_a(\omega)$ and $A_a(-\omega) = A_a(\omega)^\dagger$. Let $\gamma_a : \Omega_H \to [0, \infty)$ be bath spectral densities satisfying the **KMS detailed-balance relation** $\gamma_a(-\omega) = e^{-\beta \omega} \gamma_a(\omega)$ for all $\omega \in \Omega_H$. The **Davies generator** in the Heisenberg picture is

$$
\mathcal{L}_D^\dagger(X) := \sum_{a \in \mathcal{A}} \sum_{\omega \in \Omega_H} \gamma_a(\omega) \left(A_a(\omega)^\dagger X A_a(\omega) - \frac{1}{2} \bigl\{A_a(\omega)^\dagger A_a(\omega), X\bigr\}\right).
$$

Then $\mathcal{L}_D^\dagger$ is GNS-self-adjoint with respect to $\sigma_\beta$, preserves $\sigma_\beta$ ($\mathcal{L}_D(\sigma_\beta) = 0$), and is primitive (unique stationary state $\sigma_\beta$) whenever $\gamma_a(\omega) > 0$ for all $(a, \omega)$ and $\{A_a(\omega)\}$ generates the full operator algebra $\mathcal{L}(\mathcal{H})$.

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) generator](gkls-lindblad-master-equation-generator.md)
- [Quantum GNS and KMS detailed balance for thermal semigroups](quantum-kms-and-gns-detailed-balance.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) generator](gkls-lindblad-master-equation-generator.md)
- [Quantum GNS and KMS detailed balance for thermal semigroups](quantum-kms-and-gns-detailed-balance.md)

## Sources

- E. B. Davies, *Markovian master equations*, Communications in Mathematical Physics 39(2) (1974), 91–110, [DOI:10.1007/BF01608389](https://doi.org/10.1007/BF01608389).
- E. B. Davies, *Generators of dynamical semigroups*, Journal of Functional Analysis 34(3) (1979), 421–432, [DOI:10.1016/0022-1236(79)90085-5](https://doi.org/10.1016/0022-1236(79)90085-5).
- H. Spohn and J. L. Lebowitz, *Irreversible thermodynamics for quantum systems weakly coupled to thermal reservoirs*, Advances in Chemical Physics 38 (1978), 109–142, [DOI:10.1002/9780470142578.ch2](https://doi.org/10.1002/9780470142578.ch2).
- M. J. Kastoryano and F. G. S. L. Brandão, *Quantum Gibbs samplers: the commuting case*, Communications in Mathematical Physics 346(3) (2016), 915–957, §IV.A (Eqs. (30)–(33) and Lemma 11), [DOI:10.1007/s00220-016-2641-8](https://doi.org/10.1007/s00220-016-2641-8), [arXiv:1409.3435](https://arxiv.org/abs/1409.3435).
