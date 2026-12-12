# Degradable channels, single-letter quantum capacity and the erasure channel

If a channel $\Phi$ is degradable ($\Phi^c = \mathcal{D} \circ \Phi$), its coherent information is additive and $Q(\Phi) = Q^{(1)}(\Phi)$; if $\Phi$ is antidegradable ($\Phi = \mathcal{A} \circ \Phi^c$), then $Q(\Phi) = 0$. For the $d$-dimensional erasure channel $\mathcal{E}_p$, $Q(\mathcal{E}_p) = \max(0, 1 - 2p)\log_2 d$.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel with complementary channel $\Phi^c : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_E)$. Call $\Phi$ *degradable* if there exists a quantum channel $\mathcal{D} : \mathcal{L}(\mathcal{H}_B) \to \mathcal{L}(\mathcal{H}_E)$ such that $\Phi^c = \mathcal{D} \circ \Phi$, and *antidegradable* if there exists a quantum channel $\mathcal{A} : \mathcal{L}(\mathcal{H}_E) \to \mathcal{L}(\mathcal{H}_B)$ such that $\Phi = \mathcal{A} \circ \Phi^c$.

**(1) Additivity for degradable channels.** (Devetak–Shor 2005, Section B, equation (18); Wilde 2017, Theorem 13.5.1) If $\Phi_1$ and $\Phi_2$ are degradable channels, then $Q^{(1)}(\Phi_1 \otimes \Phi_2) = Q^{(1)}(\Phi_1) + Q^{(1)}(\Phi_2)$, and in particular for every degradable channel $\Phi$,

$$
Q(\Phi) = Q^{(1)}(\Phi) = \sup_\rho I_c(\rho, \Phi).
$$

**(2) Vanishing capacity for antidegradable channels.** If $\Phi$ is antidegradable, then $\Phi^{\otimes n}$ is antidegradable and $I_c(\rho, \Phi^{\otimes n}) \le 0$ for every $n \ge 1$ and every input $\rho$, so $Q(\Phi) = 0$.

**(3) Exact capacity of the quantum erasure channel.** (Bennett–DiVincenzo–Smolin 1997; Wilde 2017, Proposition 24.7.1) For $p \in [0, 1]$ and $d \ge 1$, the $d$-dimensional quantum erasure channel $\mathcal{E}_p(\rho) = (1 - p)\rho + p\operatorname{Tr}(\rho)|e\rangle\langle e|$ (with $|e\rangle \perp \mathbb{C}^d$) has complementary channel $\mathcal{E}_p^c = \mathcal{E}_{1 - p}$; it is degradable for $p \in [0, 1/2]$ and antidegradable for $p \in [1/2, 1]$, yielding

$$
Q(\mathcal{E}_p) = \max(0,\, 1 - 2p)\,\log_2 d.
$$

## Proof sketch

For (1), let $V_D : \mathcal{H}_B \to \mathcal{H}_E \otimes \mathcal{H}_F$ dilate $\mathcal{D}$ and evaluate $I_c(\rho_{A_1 A_2}, \Phi_1 \otimes \Phi_2) = S(B_1 B_2) - S(E_1 E_2)$; applying strong subadditivity (via data processing of relative entropy under partial trace) to the output of $\mathcal{D}_1 \otimes \mathcal{D}_2$ yields $S(B_1 B_2) - S(E_1 E_2) \le [S(B_1) - S(E_1)] + [S(B_2) - S(E_2)] = I_c(\rho_{A_1}, \Phi_1) + I_c(\rho_{A_2}, \Phi_2)$. For (2), data processing of coherent information under $\mathcal{A}$ gives $I_c(\rho, \Phi) = S(\mathcal{A}(\Phi^c(\rho))) - S(\Phi^c(\rho)) \le -I_c(\rho, \Phi)$ via symmetry, forcing $I_c(\rho, \Phi) \le 0$ (or by no-cloning, since $\mathcal{A}$ enables symmetric extension of the output to two receivers). For (3), the explicit isometric dilation $V|\psi\rangle = \sqrt{1-p}|\psi\rangle_B|e\rangle_E + \sqrt{p}|e\rangle_B|\psi\rangle_E$ shows $\mathcal{E}_p^c = \mathcal{E}_{1-p}$, which satisfies $\mathcal{E}_{1-p} = \mathcal{E}_{(1-2p)/(1-p)} \circ \mathcal{E}_p$ for $p \le 1/2$, and $I_c(\rho, \mathcal{E}_p) = (1 - 2p)S(\rho)$ is maximized at $\rho = I/d$.

## Depends on

- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)
- [Weak converse for quantum capacity via regularized coherent information](quantum-capacity-converse-via-regularized-coherent-information.md)

## Proof depends on

- [Lloyd–Shor–Devetak (LSD) quantum capacity theorem](lloyd-shor-devetak-quantum-capacity-theorem.md)
- [Monotonicity of quantum relative entropy under partial trace](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-partial-trace-monotonicity.md)
- [Quantum data-processing inequality for coherent information](data-processing-inequality-for-coherent-information.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- I. Devetak and P. W. Shor, *The capacity of a quantum channel for simultaneous transmission of classical and quantum information*, Commun. Math. Phys. 256 (2005), 287–303, Section B, equation (18). <https://doi.org/10.1007/s00220-005-1317-6>
- C. H. Bennett, D. P. DiVincenzo and J. A. Smolin, *Capacities of quantum erasure channels*, Phys. Rev. Lett. 78 (1997), 3217–3220, equations (1)–(4). <https://doi.org/10.1103/PhysRevLett.78.3217>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 13.5.1 and Proposition 24.7.1. <https://doi.org/10.1017/9781316809976>
