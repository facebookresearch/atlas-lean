# Bias-preserving topological Toffoli gate on cat qubits

For three bosonic cat modes, the conditional jump operator $L_{\mathrm{CCX}}(t)$ has an exact instantaneous eight-dimensional dark code space rotating the target branch $|-\alpha, -\alpha\rangle$ by $\theta(t) : 0 \to \pi$; in the large-cat adiabatic approximation, this implements a native bias-preserving Toffoli ($\mathrm{CCX}$) gate up to a removable deterministic geometric phase.

Consider three bosonic modes $\mathcal{H} = \ell^2(\mathbb{N})^{\otimes 3}$ with annihilation operators $a_1, a_2$ (controls) and $a_3$ (target), real amplitude $\alpha > 0$, and linear schedule $\theta(t) = \pi t / T$ over $t \in [0, T]$ (so $\dot{\theta} = \pi / T$, $\theta(0) = 0$, $\theta(T) = \pi$).

**(Theorem, Guillaud–Mirrahimi 2019, Section IV.E and Table II.)** Define the time-dependent three-mode target stabilization jump operator

$$
L_{\mathrm{CCX}}(t) = a_3^2 - \alpha^2 - \frac{1}{4}\bigl(e^{2i\theta(t)} - 1\bigr)(a_1 - \alpha)(a_2 - \alpha),
$$

together with single-mode control stabilizers $L_1 = a_1^2 - \alpha^2$, $L_2 = a_2^2 - \alpha^2$ and the conditional target rotation Hamiltonian $H_{\mathrm{CCX}}(t) = -\frac{\dot{\theta}(t)}{2}\Bigl[\frac{a_1 - \alpha}{2\alpha} \otimes \frac{a_2 - \alpha}{2\alpha} \otimes (a_3^\dagger a_3 - \alpha^2) + \mathrm{H.c.}\Bigr]$ (Guillaud–Mirrahimi 2019, Table II, with $\dot{\theta} = \pi / T$).

**(1) Exact instantaneous eight-dimensional dark code space.** At every $t \in [0, T]$ and every $\alpha > 0$, the common kernel $\ker(L_1) \cap \ker(L_2) \cap \ker(L_{\mathrm{CCX}}(t))$ is the exact eight-dimensional subspace spanned by the three-mode coherent basis states

$$
\bigl\{|s_1 \alpha\rangle \otimes |s_2 \alpha\rangle \otimes |s_3 \alpha\rangle : (s_1, s_2) \neq (-1, -1)\bigr\} \;\cup\; \bigl\{|-\alpha\rangle \otimes |-\alpha\rangle \otimes |\pm e^{i\theta(t)}\alpha\rangle\bigr\},
$$

where $s_1, s_2, s_3 \in \{+1, -1\}$.

**(2) Large-cat adiabatic Toffoli realization and bias preservation.** As in the two-mode $\mathrm{CNOT}$ gate, non-orthogonality of $|\pm\alpha\rangle$ precludes an exact conditional coherent-state swap at finite $\alpha$. In the large-cat, adiabatic approximation ($|\alpha|$ large and $\kappa_2 |\alpha|^2 T \gg 1$; Guillaud–Mirrahimi 2019, Section IV.E), adiabatic transport over $t \in [0, T]$ approximately swaps $|0_L\rangle_3 \leftrightarrow |1_L\rangle_3$ on mode $3$ if and only if both control modes occupy $|1_L\rangle \approx |-\alpha\rangle$, implementing logical $\mathrm{CCX}_{1,2 \to 3}$ up to the deterministic geometric phase acquired on the $|1_L, 1_L\rangle$ branch, which the source removes by the choice of path or by applying $Z(\theta)$ and $\mathrm{CZ}(\theta)$ operations. Because every branch preserves coherent-state separation $2\alpha$ on all three modes at every $t \in [0, T]$, in the large-cat adiabatic approximation single-photon loss propagates dominantly into diagonal logical $Z$-type errors while errors containing $X$ or $Y$ Pauli factors remain exponentially suppressed in $|\alpha|^2$.

## Proof sketch

On any control coherent product state $|s_1 \alpha, s_2 \alpha\rangle$ with $s_1, s_2 \in \{+1, -1\}$, the operator $\frac{1}{4}(a_1 - \alpha)(a_2 - \alpha)$ acts with exact eigenvalue $\frac{\alpha^2}{4}(s_1 - 1)(s_2 - 1)$, which equals $+\alpha^2$ when $(s_1, s_2) = (-1, -1)$ and $0$ for the other three pairs $(+1,+1), (+1,-1), (-1,+1)$. Substituting into $L_{\mathrm{CCX}}(t)$ gives

$$
a_3^2 - \alpha^2 - \bigl(e^{2i\theta(t)} - 1\bigr)\alpha^2 = a_3^2 - e^{2i\theta(t)}\alpha^2
$$

on the $|-\alpha, -\alpha\rangle$ control branch and $a_3^2 - \alpha^2$ on the other three branches, proving (1) exactly. In the large-cat adiabatic approximation, the Zeno projection of $\frac{1}{2}\bigl(\frac{a_1 - \alpha}{2\alpha} \otimes \frac{a_2 - \alpha}{2\alpha} + \mathrm{H.c.}\bigr)$ onto $\mathcal{C}_\alpha^{\otimes 2}$ approaches $|1_L, 1_L\rangle\langle 1_L, 1_L| + O(e^{-2\alpha^2})$, supplying the conditional target rotation $-\dot{\theta}(t)(a_3^\dagger a_3 - \alpha^2)$ on the $|1_L, 1_L\rangle$ branch up to exponentially small finite-$\alpha$ corrections; at $\theta(T) = \pi$, $e^{i\pi} = -1$ swaps $|0_L\rangle_3 \leftrightarrow |1_L\rangle_3$ on $|1_L, 1_L\rangle$ up to the deterministic geometric phase (Guillaud–Mirrahimi 2019, Section IV.E).

## Depends on

- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)

## Proof depends on

- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)
- [Second-order adiabatic elimination for open quantum systems](../../../open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053 (`arXiv:1904.09474`), Section IV.E and Table II. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053), [https://arxiv.org/abs/1904.09474](https://arxiv.org/abs/1904.09474)
