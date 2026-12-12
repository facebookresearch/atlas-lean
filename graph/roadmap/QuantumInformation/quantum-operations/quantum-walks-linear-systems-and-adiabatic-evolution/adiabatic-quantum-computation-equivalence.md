# Aharonov–van Dam–Kempe–Landau–Lloyd–Regev theorem: adiabatic quantum computation equals the circuit model

Adiabatic quantum computation driven by slowly varying local Hamiltonians is polynomially equivalent in computational power to the standard quantum circuit model ($\mathsf{BQP}$).

**Theorem (Aharonov, van Dam, Kempe, Landau, Lloyd, and Regev, 2004/2007).** Standard adiabatic quantum computation with $k$-local Hamiltonians (and even $2$-local nearest-neighbor Hamiltonians on a 2D grid of six-state particles with polynomially bounded interaction norms) is polynomially equivalent to the standard quantum circuit model:

1. (**Circuit simulates adiabatic**) Any adiabatic evolution $H(s) = (1 - s) H_{\mathrm{init}} + s H_{\mathrm{final}}$ over $n$ qubits with $O(1)$-local terms of norm $\mathrm{poly}(n)$ and minimum spectral gap $\Delta \ge 1/\mathrm{poly}(n)$ can be simulated to trace distance $\varepsilon$ by a quantum circuit of size $\mathrm{poly}(n, \Delta^{-1}, \varepsilon^{-1})$ via Trotter–Suzuki product formulas.
2. (**Adiabatic simulates circuit**) Conversely, any quantum circuit of $L$ gates on $n$ qubits can be simulated to accuracy $\varepsilon$ by an adiabatic evolution along a $3$-local qubit Hamiltonian path (or a $2$-local nearest-neighbor Hamiltonian path on a 2D grid of six-state particles) $H(s) = (1 - s) H_{\mathrm{init}} + s H_{\mathrm{final}}$ whose ground-state spectral gap satisfies $\Delta(s) = \Omega(1 / \mathrm{poly}(L))$ for all $s \in [0, 1]$, requiring total adiabatic evolution time $\mathrm{poly}(n, L, \varepsilon^{-1})$.

## Depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)
- [BQP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)
- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Proof depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)
- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Expansion

Formalize Kitaev's Feynman–clock history-state Hamiltonian $H_{\mathrm{circuit}} = H_{\mathrm{in}} + H_{\mathrm{clock}} + H_{\mathrm{prop}}$ for an $L$-gate quantum circuit (padded with $L$ identity gates at the end so the final output state has constant overlap with the history state), together with the trivial initial Hamiltonian $H_{\mathrm{init}}$ whose unique ground state is the $t = 0$ history state $|\psi_0\rangle \otimes |0\rangle_{\mathrm{clock}}$. Prove that along the linear interpolation $H(s) = (1 - s) H_{\mathrm{init}} + s H_{\mathrm{circuit}}$, $H(s)$ block-diagonalizes in the clock-propagation basis into an explicit tridiagonal $(L+1) \times (L+1)$ matrix whose spectral gap is lower-bounded by $\Omega(L^{-2})$ for every $s \in [0, 1]$ (via conductance / Cheeger inequality on the path graph). Combine with the rigorous adiabatic theorem and Aharonov et al.'s 2D six-state nearest-neighbor clock construction to complete the equivalence.

## Sources

- D. Aharonov, W. van Dam, J. Kempe, Z. Landau, S. Lloyd, and O. Regev, "Adiabatic quantum computation is equivalent to standard quantum computation", *SIAM Journal on Computing* 37(1) (2007), 166–194 (conference version: *FOCS 2004*, 42–51).
