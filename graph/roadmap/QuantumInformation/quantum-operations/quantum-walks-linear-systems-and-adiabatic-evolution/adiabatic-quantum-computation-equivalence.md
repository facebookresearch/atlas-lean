# Aharonov–van Dam–Kempe–Landau–Lloyd–Regev theorem: adiabatic quantum computation equals the circuit model

Adiabatic quantum computation driven by slowly varying local Hamiltonians is polynomially equivalent in computational power to the standard quantum circuit model ($\mathsf{BQP}$).

**Theorem (Aharonov, van Dam, Kempe, Landau, Lloyd, and Regev, 2004/2007, Theorems 1.1 and 1.3).** Measure the running time of an adiabatic computation along a linear Hamiltonian path $H(s) = (1 - s) H_{\mathrm{init}} + s H_{\mathrm{final}}$ ($s \in [0, 1]$) of evolution duration $T$ by $T \cdot \max_{s \in [0, 1]} \|H(s)\|$ (ruling out trivial Hamiltonian rescaling). Then standard adiabatic quantum computation with $O(1)$-local Hamiltonians is polynomially equivalent to the standard quantum circuit model:

1. (**Circuit simulates adiabatic**) Any adiabatic evolution over $n$ qubits with $O(1)$-local terms of norm $\mathrm{poly}(n)$ and minimum spectral gap $\Delta \ge 1/\mathrm{poly}(n)$ can be simulated to trace distance $\varepsilon$ by a quantum circuit of size $\mathrm{poly}(n, T \max_s \|H(s)\|, \varepsilon^{-1})$ via Trotter–Suzuki product formulas.
2. (**Adiabatic simulates circuit, Theorems 1.1 and 1.3**) Conversely, for any $L$-gate quantum circuit $U$ on $n$ qubits and any accuracy parameter $\varepsilon \in (0, 1)$, there is an adiabatic evolution along a $3$-local qubit Hamiltonian path (Theorem 1.1), as well as a $2$-local nearest-neighbor Hamiltonian path on a 2D grid of six-state particles (Theorem 1.3), whose running time $T \cdot \max_s \|H(s)\|$ is $\mathrm{poly}(n, L, \varepsilon^{-1})$ and whose final state (after tracing out clock/ancilla registers) is within trace distance $\varepsilon$ of $U |0^n\rangle$.

## Depends on

- [Quantum adiabatic evolution and instantaneous spectral gap](quantum-adiabatic-evolution-and-instantaneous-spectral-gap.md)
- [BQP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)

## Proof depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)
- [History-state completeness bound](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/history-state-completeness-bound.md)
- [Finite-dimensional Hamiltonian simulation problem and query models](../hamiltonian-simulation-and-product-formulas/hamiltonian-simulation-problem.md)
- [Higher-order Suzuki fractal product formulas](../hamiltonian-simulation-and-product-formulas/suzuki-fractal-product-formulas.md)

## Expansion

Formalize Kitaev's Feynman–clock history-state Hamiltonian $H_{\mathrm{circuit}} = H_{\mathrm{in}} + H_{\mathrm{clock}} + H_{\mathrm{prop}}$ for an $L$-gate quantum circuit padded with $L_{\mathrm{pad}} = \Theta(L / \varepsilon)$ trailing identity gates (so that the final output state $U |0^n\rangle$ occupies a $1 - O(\varepsilon)$ fraction of the history state, yielding trace distance $\le \varepsilon$ after tracing out the clock register), together with $H_{\mathrm{init}}$ whose unique ground state is the $t = 0$ history state. In addition to the ground-state energy bound ([history-state completeness](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/history-state-completeness-bound.md)), add a planned proof-prerequisite page for the $\Omega(1 / (L + L_{\mathrm{pad}})^2)$ spectral-gap lower bound on the tridiagonal clock-propagation block along $H(s)$ for all $s \in [0, 1]$. Combine with [the rigorous adiabatic theorem](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md), the 2D six-state nearest-neighbor clock construction (Theorem 1.3), and Trotter–Suzuki Hamiltonian simulation ([Hamiltonian simulation](../hamiltonian-simulation-and-product-formulas/hamiltonian-simulation-problem.md), [Suzuki product formulas](../hamiltonian-simulation-and-product-formulas/suzuki-fractal-product-formulas.md)) for the converse.

## Sources

- D. Aharonov, W. van Dam, J. Kempe, Z. Landau, S. Lloyd, and O. Regev, "Adiabatic quantum computation is equivalent to standard quantum computation", *SIAM Journal on Computing* 37(1) (2007), 166–194, Theorems 1.1 and 1.3 (reprinted in *SIAM Review* 50(4) (2008), 755–787; conference version: *FOCS 2004*, 42–51).
