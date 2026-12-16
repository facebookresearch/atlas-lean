# Draper quantum Fourier-transform phase adder

With the exact quantum Fourier transform, Draper's phase adder adds a constant or a quantum register in place, modulo $2^n$, without carry ancillas. For a constant addend, replacing the exact transforms by the banded transforms in item (2) approximates the addition.

Let $n \ge 1$ be an integer, let $\mathrm{QFT}_{2^n}$ denote the $n$-qubit quantum Fourier transform mapping $|b\rangle \mapsto 2^{-n/2} \sum_{y=0}^{2^n - 1} e^{2\pi i b y / 2^n} |y\rangle$ (with little-endian bit representation $b = \sum_{j=0}^{n-1} b_j 2^j$), and let $R_k = \operatorname{diag}(1, e^{2\pi i / 2^k})$ ($1 \le k \le n$) be the single-qubit dyadic phase rotation.

**(Theorem, Draper QFT Adder; Beauregard 2003, Section 2.1; Barenco et al. 1996).**

**(1) Exact Fourier-basis constant and quantum-register addition.** For any classical constant $c \in \{0, \dots, 2^n - 1\}$, define the single-qubit diagonal layer $\Phi(c) = \bigotimes_{j=0}^{n-1} P_j(c)$, where output qubit $j$ (carrying bit $y_j$ of $y = \sum_{j=0}^{n-1} y_j 2^j$, or equivalently bit $n - 1 - j$ in standard bit-reversed QFT circuit output order) receives the phase gate $\operatorname{diag}(1, \exp(2\pi i c / 2^{n - j}))$ (a product of at most $n - j$ dyadic gates $R_k$). Then for every computational basis state $|b\rangle$,

$$
\mathrm{QFT}_{2^n}^\dagger\, \Phi(c)\, \mathrm{QFT}_{2^n} |b\rangle = |(b + c) \bmod 2^n\rangle,
$$

using $0$ carry ancillas and $n$ single-qubit phase rotations inside the Fourier basis (or controlled-$R_k$ gates for quantum-register addition (Beauregard 2003, Fig. 2) $|a\rangle |b\rangle \mapsto |a\rangle |(a + b) \bmod 2^n\rangle$).

**(2) Banded approximate QFT variant.** Omitting the controlled rotations $R_k$ with $k>k_{\max}$ leaves $O(n(k_{\max}+1))$ gates per transform, and each banded transform is within $O(n\,2^{-k_{\max}})$ of the exact one (Beauregard 2003, Section 2.5). Using these transforms on both sides of $\Phi(c)$ therefore gives an error $O(n\,2^{-k_{\max}})$ relative to the exact constant adder. At a fixed target error the cutoff can be chosen logarithmic in $n$, giving $O(n\lg n)$ gates.

## Depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)

## Proof depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185, Sections 2.1 and 2.5. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
- A. Barenco, A. Ekert, K.-A. Suominen and P. Törmä, *Approximate quantum Fourier transform and decoherence*, Phys. Rev. A 54 (1996), 139–146, Section III. [https://doi.org/10.1103/PhysRevA.54.139](https://doi.org/10.1103/PhysRevA.54.139)
