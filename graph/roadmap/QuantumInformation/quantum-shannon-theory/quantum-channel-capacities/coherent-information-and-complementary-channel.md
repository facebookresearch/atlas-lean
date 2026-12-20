# Complementary channel and coherent-information representation

Every quantum channel $\Phi(\rho) = \operatorname{Tr}_E(V \rho V^*)$ induces a complementary channel $\Phi^c(\rho) = \operatorname{Tr}_B(V \rho V^*)$ unique up to output isometry, and the coherent information of $\Phi$ on input $\rho$ satisfies $I_c(\rho, \Phi) = S(\Phi(\rho)) - S(\Phi^c(\rho)) = -S(R|B)_{(\mathrm{id}_R \otimes \Phi)(|\psi\rangle\langle\psi|)}$.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions, and let $V : \mathcal{H}_A \to \mathcal{H}_B \otimes \mathcal{H}_E$ be a Stinespring isometry ($\Phi(X) = \operatorname{Tr}_E(V X V^*)$).

**(1) Complementary channel and isometric uniqueness.** (Wilde 2017, Definitions 5.2.2 and 13.5.1; Watrous 2018, Section 8.1.1) The *complementary channel* $\Phi^c : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_E)$ associated with $V$ is $\Phi^c(X) = \operatorname{Tr}_B(V X V^*)$. Any two Stinespring isometries $V_1, V_2$ for $\Phi$ are related on their environment ranges by a partial isometry, so $\Phi_1^c$ and $\Phi_2^c$ are isometrically equivalent and therefore $S(\Phi_1^c(\rho)) = S(\Phi_2^c(\rho))$ for every state $\rho$.

**(2) Complementary-channel identity for coherent information.** (Schumacher–Nielsen 1996, Section IV; Watrous 2018, Section 8.1.1, Definition 8.14, eq. (8.39); Wilde 2017, Definitions 11.5.1 and 13.5.1) For any density operator $\rho$ on $\mathcal{H}_A$ with purification $|\psi_{RA}\rangle \in \mathcal{H}_R \otimes \mathcal{H}_A$, writing $\omega_{RB} = (\mathrm{id}_R \otimes \Phi)(|\psi_{RA}\rangle\langle\psi_{RA}|)$ and using entropy in bits, the *coherent information* $I_c(\rho, \Phi) = S(\omega_B) - S(\omega_{RB}) = -S(R|B)_\omega$ satisfies

$$
I_c(\rho, \Phi) = S\bigl(\Phi(\rho)\bigr) - S\bigl(\Phi^c(\rho)\bigr),
$$

and the *single-letter channel coherent information* $Q^{(1)}(\Phi) = \sup_\rho I_c(\rho, \Phi)$ is always nonnegative: $Q^{(1)}(\Phi) \ge 0$ (attained below by any pure input state $|\phi\rangle\langle\phi|$, for which $I_c(|\phi\rangle\langle\phi|, \Phi) = 0$).

## Proof sketch

Let $|\Psi_{RBE}\rangle = (I_R \otimes V)|\psi_{RA}\rangle$ purify $\omega_{RB}$ on $\mathcal{H}_R \otimes \mathcal{H}_B \otimes \mathcal{H}_E$. Its marginals are $\omega_{RB} = \operatorname{Tr}_E|\Psi_{RBE}\rangle\langle\Psi_{RBE}|$ and $\omega_E = \operatorname{Tr}_{RB}|\Psi_{RBE}\rangle\langle\Psi_{RBE}| = \Phi^c(\rho)$. Because $|\Psi_{RBE}\rangle$ is pure, its bipartite Schmidt spectra across $(RB)|E$ coincide, giving $S(\omega_{RB}) = S(\omega_E) = S(\Phi^c(\rho))$, hence $I_c(\rho, \Phi) = S(\Phi(\rho)) - S(\Phi^c(\rho))$. For any pure input $|\phi\rangle\langle\phi|$, $V|\phi\rangle$ is pure on $BE$, so $S(\Phi(|\phi\rangle\langle\phi|)) = S(\Phi^c(|\phi\rangle\langle\phi|))$ and $I_c(|\phi\rangle\langle\phi|, \Phi) = 0$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Stinespring dilation theorem](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/stinespring-dilation.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- B. Schumacher and M. A. Nielsen, *Quantum data processing and error correction*, Phys. Rev. A 54 (1996), 2629–2635, Sections IV–V. <https://doi.org/10.1103/PhysRevA.54.2629>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 8.1.1, Definition 8.14, equation (8.39). <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Definitions 5.2.2, 11.5.1 and 13.5.1. <https://doi.org/10.1017/9781316809976>
