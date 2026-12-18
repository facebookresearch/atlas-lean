# Draper quantum Fourier-transform phase adder

With the exact quantum Fourier transform, Draper's phase adder adds a constant or a quantum register in place, modulo $2^n$, without carry ancillas. For a constant addend, replacing the exact transforms by the banded transforms in item (2) approximates the addition.

Let $n \ge 1$ be an integer, let $\mathrm{QFT}_{2^n}$ denote the $n$-qubit quantum Fourier transform mapping $|b\rangle \mapsto 2^{-n/2} \sum_{y=0}^{2^n - 1} e^{2\pi i b y / 2^n} |y\rangle$ (with little-endian bit representation $b = \sum_{j=0}^{n-1} b_j 2^j$), and let $R_k = \operatorname{diag}(1, e^{2\pi i / 2^k})$ ($1 \le k \le n$) be the single-qubit dyadic phase rotation.

**(Theorem, Draper QFT Adder; Beauregard 2003, Sections 2.1 and 2.5; Barenco et al. 1996, Sections II and III).**

**(1) Exact Fourier-basis constant and quantum-register addition.** For any classical constant $c \in \{0, \dots, 2^n - 1\}$, define the single-qubit diagonal layer $\Phi(c) = \bigotimes_{j=0}^{n-1} P_j(c)$, where output qubit $j$ (carrying bit $y_j$ of $y = \sum_{j=0}^{n-1} y_j 2^j$, or equivalently bit $n - 1 - j$ in standard bit-reversed QFT circuit output order) receives the phase gate $\operatorname{diag}(1, \exp(2\pi i c / 2^{n - j}))$ (a product of at most $n - j$ dyadic gates $R_k$). Then for every computational basis state $|b\rangle$,

$$
\mathrm{QFT}_{2^n}^\dagger\, \Phi(c)\, \mathrm{QFT}_{2^n} |b\rangle = |(b + c) \bmod 2^n\rangle,
$$

using $0$ carry ancillas and $n$ single-qubit phase rotations inside the Fourier basis (or controlled-$R_k$ gates for quantum-register addition (Beauregard 2003, Fig. 2) $|a\rangle |b\rangle \mapsto |a\rangle |(a + b) \bmod 2^n\rangle$).

**(2) Banded approximate QFT variant.** Let $n \ge 2$ and $2 \le k_{\max} \le n$, and omit from the exact transform circuit every controlled rotation $R_k$ with $k > k_{\max}$. The rotation $R_k$ contributes the phase term with denominator $2^k$, and the approximate transform of degree $m$ of Barenco et al. keeps the terms with denominators up to $2^m$, so the banded circuit is their transform of degree $m = k_{\max}$; in particular degree $2$ keeps the nearest-neighbour rotation $R_2$ (Barenco et al. 1996, Section II, Eq. (5), and Section III, Fig. 2). The banded circuit has $O(n\,k_{\max})$ gates, and each of its matrix entries equals the corresponding entry of the exact circuit times a phase factor $e^{i\epsilon}$ with $|\epsilon| \le 2\pi n\,2^{-k_{\max}}$ (Barenco et al. 1996, Section III). This is an entrywise phase tolerance for each transform, not an error bound for the adder. For a target phase tolerance $0 < \delta \le 1$, use $k_{\max} = \min\{n, \lceil \log_2(2\pi n/\delta) \rceil\}$. If the cutoff is $n$ the circuit is exact; otherwise the phase bound is at most $\delta$. The gate count is $O(n\lg(n/\delta))$ per transform, or $O(n \lg n)$ at fixed tolerance (Beauregard 2003, Section 2.5).

## Depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)

## Proof depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185, Sections 2.1 and 2.5 (read in arXiv:quant-ph/0205095v3). [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
- A. Barenco, A. Ekert, K.-A. Suominen and P. Törmä, *Approximate quantum Fourier transform and decoherence*, Phys. Rev. A 54 (1996), 139–146, Section II, Eq. (5), and Section III, Fig. 2 (Sections 2 and 3 of arXiv:quant-ph/9601018v1). [https://doi.org/10.1103/PhysRevA.54.139](https://doi.org/10.1103/PhysRevA.54.139)
