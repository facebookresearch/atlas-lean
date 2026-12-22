# Solovay–Kitaev compilation of bounded-width circuits

Let $\mathcal{G}$ be an [instruction set](instruction-set.md) for $SU(d)$, with $d$ fixed, and let $c = \ln 5 / \ln(3/2) \approx 3.97$ be the exponent given by
Dawson and Nielsen's proof. For a circuit of $N$ gates $U_1, \dots, U_N \in SU(d)$ and every $\varepsilon > 0$, approximating each $U_j$ within
$\varepsilon / N$ gives a finite sequence $g_1, \dots, g_m$ of elements of $\mathcal{G}$ with

$$m = O\big(N \log^{c}(N/\varepsilon)\big) \qquad\text{and}\qquad \| U_N \cdots U_1 - g_1 \cdots g_m \| < \varepsilon ,$$

the implied constant depending on $\mathcal{G}$ only (the bound concerns $\varepsilon \to 0$).

## Depends on

- [Instruction set for $SU(d)$](instruction-set.md)

## Proof depends on

- [Solovay-Kitaev theorem](../../quantum-operations/solovay-kitaev-gate-compilation/solovay-kitaev-theorem.md)
- [Approximating a group commutator](approximating-a-group-commutator.md)
- [Finite nets from an instruction set](epsilon-nets-from-an-instruction-set.md)
- [The Solovay–Kitaev recursion step](solovay-kitaev-recursion-step.md)
- [Approximate balanced group commutators in $SU(d)$](approximate-balanced-group-commutators-in-sud.md)
- [Telescoping bound for products of contractions](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/unitary-error-budgets/norm-list-of-fn-prod-sub-le.md)

## Background

- [Clifford plus $T$ is universal](clifford-plus-t-is-universal.md)

## Sources

- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*, Quantum Inf. Comput. 6 (2006), 81–95, arXiv:quant-ph/0505030, Section 2, Theorem 1 and the discussion after it (compilation of an $m$-gate circuit: each gate to accuracy $\epsilon/m$, $O(m \log^{3.97}(m/\epsilon))$ instructions), and Section 3, equations (8)–(9) and the sentence after them (the exponent $\ln 5/\ln(3/2) \approx 3.97$ for qubits), and Section 5.1 (the same exponent for $SU(d)$).
- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 4.5 (polylog$(1/\epsilon)$ gates suffice).
