# Childs–Kothari–Somma: quantum linear systems with polylogarithmic precision dependence

Childs, Kothari and Somma solved the quantum linear systems problem with query complexity linear in the condition number up to polylogarithmic factors and polylogarithmic in the inverse precision, an exponential improvement in precision over the Harrow–Hassidim–Lloyd algorithm.

**Theorem (Childs–Kothari–Somma, 2017).** Let $A$ be an $N \times N$ Hermitian matrix with at most $s$ nonzero entries per row, accessible through sparse-access oracles, with all eigenvalues in $[-1, -1/\kappa] \cup [1/\kappa, 1]$ for a known $\kappa \ge 1$, and let $|b\rangle$ be prepared by a unitary $U_b$. For every $\varepsilon \in (0, 1)$ there is a quantum algorithm that, with constant success probability (and a flag indicating success), outputs a state $\varepsilon$-close in Euclidean norm to $|x\rangle = A^{-1}|b\rangle / \|A^{-1}|b\rangle\|$, using

$$
O\bigl(s \kappa \, \mathrm{polylog}(s \kappa / \varepsilon)\bigr)
$$

queries to the oracles for $A$, and $O(\kappa \, \mathrm{polylog}(s\kappa/\varepsilon))$ uses of $U_b$ and its inverse.

## Expansion

The function $1/x$ on $[-1, -1/\kappa] \cup [1/\kappa, 1]$ is approximated to error $\varepsilon$ either by a linear combination of $e^{-i A t_j}$ (a Fourier expansion) or by Chebyshev polynomials of $A$ realized through a quantum walk; each expansion has $\tilde O(\kappa)$ effective length and $O(\kappa \log(\kappa/\varepsilon))$-bounded coefficient norm. The linear-combination-of-unitaries lemma implements the approximation probabilistically, and variable-time amplitude amplification brings the dependence on $\kappa$ down to nearly linear.

Key unstated prerequisites needed before this node is ready for formalization:

- Fourier and Chebyshev approximations of $1/x$ away from zero with explicit error and coefficient bounds.
- The linear combination of unitaries lemma and quantum-walk implementations of Chebyshev polynomials of sparse matrices.
- Variable-time amplitude amplification.

## Depends on

- [Harrow–Hassidim–Lloyd (HHL) quantum linear systems algorithm](hhl-quantum-linear-systems-algorithm.md)
- [Linear combination of unitaries (LCU): PREPARE and SELECT oracles](../lcu-qsp-and-qsvt/linear-combination-of-unitaries-prepare-select.md)

## Proof depends on

- [Harrow–Hassidim–Lloyd (HHL) quantum linear systems algorithm](hhl-quantum-linear-systems-algorithm.md)
- [Linear combination of unitaries (LCU): PREPARE and SELECT oracles](../lcu-qsp-and-qsvt/linear-combination-of-unitaries-prepare-select.md)

## Sources

- A. M. Childs, R. Kothari and R. D. Somma, “Quantum Algorithm for Systems of Linear Equations with Exponentially Improved Dependence on Precision”, *SIAM Journal on Computing* 46(6) (2017), 1920–1950, [doi:10.1137/16m1087072](https://doi.org/10.1137/16m1087072) (main theorems (Fourier and Chebyshev approaches), stated in Section 1).
