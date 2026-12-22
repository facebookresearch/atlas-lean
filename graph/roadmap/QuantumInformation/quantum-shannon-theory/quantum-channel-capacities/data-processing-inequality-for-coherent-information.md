# Quantum data-processing inequality for coherent information

Post-processing the output of a quantum channel cannot increase coherent information: for any state $\rho$ and quantum channels $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ and $\Psi : \mathcal{L}(\mathcal{H}_B) \to \mathcal{L}(\mathcal{H}_C)$, $I_c(\rho, \Psi \circ \Phi) \le I_c(\rho, \Phi) \le S(\rho)$.

Let $\mathcal{H}_A, \mathcal{H}_B, \mathcal{H}_C$ be positive finite-dimensional complex Hilbert spaces, let $\rho$ be a density operator on $\mathcal{H}_A$, and let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ and $\Psi : \mathcal{L}(\mathcal{H}_B) \to \mathcal{L}(\mathcal{H}_C)$ be quantum channels.

(Schumacher–Nielsen 1996, Sections IV and V; Nielsen–Chuang 2010, Theorem 12.10; Wilde 2017, Theorem 11.9.3)

$$
I_c(\rho, \Psi \circ \Phi) \le I_c(\rho, \Phi) \le S(\rho),
$$

with equality $I_c(\rho, \Psi \circ \Phi) = I_c(\rho, \Phi)$ if and only if $(\mathrm{id}_R \otimes (\mathcal{R}_{\omega_B, \Psi} \circ \Psi))(\omega_{RB}) = \omega_{RB}$, where $|\psi_{RA}\rangle$ purifies $\rho$, $\omega_{RB} = (\mathrm{id}_R \otimes \Phi)(|\psi_{RA}\rangle\langle\psi_{RA}|)$, and $\mathcal{R}_{\omega_B, \Psi}$ is the Petz recovery map of $\Psi$ with reference state $\omega_B$ (Hayden–Jozsa–Petz–Winter 2004, Theorem 3 and equation (8); Wilde 2017, Corollary 12.5.1).

## Proof sketch

Let $|\psi_{RA}\rangle$ purify $\rho$, let $\omega_{RB} = (\mathrm{id}_R \otimes \Phi)(|\psi_{RA}\rangle\langle\psi_{RA}|)$, and let $W : \mathcal{H}_B \to \mathcal{H}_C \otimes \mathcal{H}_{E'}$ be a Stinespring isometry for $\Psi$. Put $\tau_{RCE'} = (I_R \otimes W)\,\omega_{RB}\,(I_R \otimes W)^*$. Since $W$ is an isometry, $S(\tau_{RCE'}) = S(\omega_{RB})$ and $S(\tau_{CE'}) = S(\omega_B)$, so $S(R|CE')_\tau = S(R|B)_\omega$. By data processing of Umegaki relative entropy under tracing out $E'$ applied to $\tau_{RCE'}$ and $\frac{I_R}{d_R} \otimes \tau_{CE'}$ (equivalently strong subadditivity $S(R|CE')_\tau \le S(R|C)_\tau$), we obtain $I_c(\rho, \Psi \circ \Phi) = -S(R|C)_\tau \le -S(R|CE')_\tau = -S(R|B)_\omega = I_c(\rho, \Phi)$. Applying this with $\Phi = \mathrm{id}_A$ yields $I_c(\rho, \Psi) \le I_c(\rho, \mathrm{id}_A) = S(\rho)$.

## Depends on

- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)
- [Petz recovery map and saturation of data processing and strong subadditivity](../entropic-inequalities-and-recovery/petz-recovery-map-and-ssa-equality-condition.md)

## Proof depends on

- [Petz recovery map and saturation of data processing and strong subadditivity](../entropic-inequalities-and-recovery/petz-recovery-map-and-ssa-equality-condition.md)
- [Monotonicity of quantum relative entropy under partial trace](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-partial-trace-monotonicity.md)
- [Stinespring dilation theorem](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/stinespring-dilation.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- P. Hayden, R. Jozsa, D. Petz and A. Winter, *Structure of states which satisfy strong subadditivity of quantum entropy with equality*, Comm. Math. Phys. 246 (2004), 359–374, Theorem 3 and equation (8). <https://doi.org/10.1007/s00220-004-1049-z>
- B. Schumacher and M. A. Nielsen, *Quantum data processing and error correction*, Phys. Rev. A 54 (1996), 2629–2635, Sections IV and V. <https://doi.org/10.1103/PhysRevA.54.2629>
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (10th anniversary ed.), Cambridge University Press, 2010, Theorem 12.10.
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 11.9.3 and Corollary 12.5.1. <https://doi.org/10.1017/9781316809976>
