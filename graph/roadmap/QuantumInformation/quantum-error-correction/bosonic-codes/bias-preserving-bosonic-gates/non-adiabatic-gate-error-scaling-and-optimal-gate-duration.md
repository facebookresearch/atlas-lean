# Non-adiabatic gate error scaling and optimal gate duration for dissipative cat gates

For a dissipative cat topological $\mathrm{CNOT}$ gate of duration $T > 0$ at fixed amplitude $|\alpha|$, non-adiabatic control-mode error $p_Z^{\mathrm{na}} = C_{\mathrm{CX}} / (|\alpha|^2 \kappa_2 T)$ competes with photon-loss dephasing $p_Z^{\mathrm{loss}} \propto |\alpha|^2 \kappa_1 T$, yielding optimal gate error $p_Z^*(\mathrm{CNOT}) = \Theta(\sqrt{\kappa_1 / \kappa_2})$.

Consider the bias-preserving two-mode dissipative cat $\mathrm{CNOT}$ gate of duration $T > 0$ at real amplitude $\alpha \ge 1$ under two-photon stabilization rate $\kappa_2 > 0$ and single-photon loss rate $\kappa_1 > 0$ satisfying $\kappa_1 \ll \kappa_2$ in the adiabatic regime $\kappa_2 \alpha^2 T \gg 1$.

**(Theorem, Guillaud–Mirrahimi 2019, Sections VI.B–VI.D; Chamberland et al. 2022, Section III.B, Eqs. (25)–(29).)** For the two-mode topological $\mathrm{CNOT}$ gate with linear schedule $\dot{\theta} = \pi / T$ and feedforward $H_{\mathrm{CX}}(t) = \frac{\pi}{4\alpha T}(a_1 + a_1^\dagger - 2\alpha)(a_2^\dagger a_2 - \alpha^2)$, the control-mode non-adiabatic $Z$-error scales as

$$
p_Z^{\mathrm{na}}(\mathrm{CNOT}, T) = \frac{C_{\mathrm{CX}}}{|\alpha|^2 \kappa_2 T},
$$

for an order-one constant $C_{\mathrm{CX}} > 0$ (e.g., $C_{\mathrm{CX}} = \pi^2 / 64$ from perturbation theory in the shifted Fock basis, Chamberland et al. 2022, Section III.B, Eq. (27), close to the value $1 / (2\pi)$ found by a numerical fit in Guillaud–Mirrahimi 2019, Section VI.B), while single-photon loss across both modes contributes $p_Z^{\mathrm{loss}}(\mathrm{CNOT}, T) = C_{\mathrm{loss}} |\alpha|^2 \kappa_1 T$ ($C_{\mathrm{loss}} > 0$). Minimizing $C_{\mathrm{loss}} |\alpha|^2 \kappa_1 T + C_{\mathrm{CX}} / (|\alpha|^2 \kappa_2 T)$ over $T > 0$ yields

$$
T_{\mathrm{opt}}^{(\mathrm{CNOT})} = \frac{1}{|\alpha|^2}\sqrt{\frac{C_{\mathrm{CX}}}{C_{\mathrm{loss}}\, \kappa_1 \kappa_2}}, \qquad p_Z^{(\mathrm{CNOT})}\bigl(T_{\mathrm{opt}}\bigr) = 2\sqrt{C_{\mathrm{loss}} C_{\mathrm{CX}}}\,\sqrt{\frac{\kappa_1}{\kappa_2}},
$$

which is independent of $|\alpha|$ at leading order and scales as $\Theta(\sqrt{\kappa_1 / \kappa_2})$.

## Proof sketch

Shifting both modes into the displaced Fock basis around $|\pm\alpha\rangle_1 \otimes |\pm e^{i\theta(t)}\alpha\rangle_2$ leaves a residual $O(\dot{\theta}) = O(\pi / T)$ non-adiabatic excitation coupling out of $\mathcal{C}_\alpha(t)$ against the $O(\kappa_2 |\alpha|^2)$ two-photon damping rate, yielding $p_Z^{\mathrm{na}} = C_{\mathrm{CX}} / (|\alpha|^2 \kappa_2 T)$ (Chamberland et al. 2022, Section III.B, Eqs. (25)–(27)). Applying the AM–GM inequality to $A T + B / T$ with $A = C_{\mathrm{loss}} |\alpha|^2 \kappa_1 > 0$ and $B = C_{\mathrm{CX}} / (|\alpha|^2 \kappa_2) > 0$ gives the unique minimizer $T_{\mathrm{opt}} = \sqrt{B / A}$ and minimum error $2\sqrt{AB} = 2\sqrt{C_{\mathrm{loss}} C_{\mathrm{CX}}}\sqrt{\kappa_1 / \kappa_2}$.

## Depends on

- [Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits](zeno-and-adiabatic-z-rotation-on-cat-qubits.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Proof depends on

- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)
- [Single-photon loss action and linear phase-flip rate on cat qubits](../driven-dissipative-and-kerr-cat-qubits/single-photon-loss-action-and-linear-phase-flip-rate.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Sections VI.B–VI.D. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section III.B, Eqs. (25)–(29). [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
