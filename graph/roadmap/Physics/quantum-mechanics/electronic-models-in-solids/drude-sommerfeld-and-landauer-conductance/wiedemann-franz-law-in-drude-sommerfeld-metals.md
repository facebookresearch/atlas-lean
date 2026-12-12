# Wiedemann–Franz law in the Drude–Sommerfeld relaxation-time model

In an isotropic three-dimensional Drude–Sommerfeld metal with elastic scattering time $\tau(E)$ smooth and positive at $E_F$, the ratio $\kappa/(\sigma T)$ of thermal to electrical conductivity converges as $T \to 0^+$ to the universal Lorenz number $L_0 = \frac{\pi^2}{3}(k_B/e)^2$.

**Theorem.** Consider an isotropic three-dimensional free-electron gas of mass $m > 0$, carrier charge $-e$ ($e > 0$), and density $n > 0$ governed by the linearized Boltzmann transport equation in the relaxation-time approximation with energy-dependent relaxation time $\tau \in C^2((0,\infty); (0,\infty))$ obeying a polynomial growth bound $\tau(E) \le C(1 + E^p)$ ($C > 0, p \ge 0$) so the transport integrals below converge, and Fermi energy $E_F > 0$. Define the transport spectral function $\Phi(E) = \frac{1}{3}v(E)^2 \tau(E) g(E)$ for $E > 0$ (where $v(E) = \sqrt{2E/m}$), and the Onsager transport integrals

$$
K_r(T) = \int_0^\infty (E - \mu(T))^r \Phi(E)\left(-\frac{\partial f_{\mathrm{FD}}}{\partial E}\right)dE, \qquad r \in \{0, 1, 2\}.
$$

In linear response, the electrical conductivity is $\sigma(T) = e^2 K_0(T)$ and the open-circuit ($\mathbf{J}_e = 0$) electronic thermal conductivity is $\kappa(T) = \frac{1}{T}\big(K_2(T) - K_1(T)^2/K_0(T)\big)$. Then as $T/T_F \to 0^+$:

$$
\sigma(T) = \frac{n e^2 \tau(E_F)}{m} + O\!\left(\left(\frac{T}{T_F}\right)^2\right), \qquad \kappa(T) = \frac{\pi^2}{3}\frac{n k_B^2 T\,\tau(E_F)}{m} + O\!\left(T\left(\frac{T}{T_F}\right)^2\right),
$$

and the Lorenz ratio satisfies the **Wiedemann–Franz law**

$$
\lim_{T \to 0^+} \frac{\kappa(T)}{\sigma(T)\,T} = L_0 := \frac{\pi^2}{3}\left(\frac{k_B}{e}\right)^2,
$$

independent of carrier mass $m$, density $n$, and the elastic scattering rate $\tau(E_F)$.

## Context

Connects the microscopic relaxation-time transport integrals to the macroscopic Lorenz ratio. The law relies on elastic scattering (identical relaxation time $\tau(E_F)$ for charge and heat currents) and breaks down when inelastic electron–phonon scattering transfers energy without relaxing momentum.

## Depends on

- [Low-temperature electronic heat capacity of a Sommerfeld metal](sommerfeld-electronic-heat-capacity.md)
- [Drift velocity, mobility and conductivity in the relaxation-time model](../../../thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/drift-velocity-mobility-and-conductivity.md)

## Proof depends on

- [Sommerfeld asymptotic expansion of Fermi–Dirac integrals](sommerfeld-expansion-for-fermi-integrals.md)
- [Sommerfeld free-electron Fermi sphere and density of states](../semiclassical-electron-transport/sommerfeld-free-electron-fermi-sphere.md)

## Expansion

Apply the Sommerfeld expansion to $K_0, K_1, K_2$: $K_0 = \Phi(E_F) + O(T^2)$, $K_1 = \frac{\pi^2}{3}(k_B T)^2 \Phi'(E_F) + O(T^4)$, and $K_2 = \frac{\pi^2}{3}(k_B T)^2 \Phi(E_F) + O(T^4)$. Hence $K_1^2/K_0 = O(T^4)$ is subleading, giving

$$
\frac{\kappa(T)}{\sigma(T)\,T} = \frac{K_2(T)}{e^2 T^2 K_0(T)} + O\!\left(\left(\frac{T}{T_F}\right)^2\right) = \frac{\pi^2}{3}\left(\frac{k_B}{e}\right)^2 + O\!\left(\left(\frac{T}{T_F}\right)^2\right).
$$

At $E_F$, using $g(E_F) = 3n/(2E_F)$ and $v_F^2 = 2E_F/m$ gives $\Phi(E_F) = n\tau(E_F)/m$, recovering the Drude formula for $\sigma$.

## Sources

- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 13, Eqs. (13.61)–(13.64), pp. 253–257.
- G. Wiedemann and R. Franz, "Ueber die Wärme-Leitungsfähigkeit der Metalle", *Annalen der Physik* 165, 497–531 (1853), [doi.org](https://doi.org/10.1002/andp.18531650802).
