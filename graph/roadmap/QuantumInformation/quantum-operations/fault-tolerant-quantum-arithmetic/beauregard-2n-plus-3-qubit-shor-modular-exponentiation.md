# Beauregard $2n + 3$-qubit QFT modular exponentiation circuit for Shor's algorithm

Combining Draper's QFT constant-adder modulo $N$, in-place modular multiplication via forward multiply-add and inverse uncomputation, and the Griffiths–Niu single-qubit semiclassical QFT compiles $n$-bit Shor order finding onto exactly $2n + 3$ qubits with $O(n^3 \lg n)$ elementary gates in depth $O(n^3)$.

Let $N \ge 3$ be an odd $n$-bit composite integer ($2^{n-1} \le N < 2^n$) and let $a \in (\mathbb{Z}/N\mathbb{Z})^\times$ be coprime to $N$.

**(Theorem, Beauregard 2003, Sections 2–3).** Shor's order-finding circuit for $(a, N)$ with precision $2n$ phase bits can be compiled onto exactly

$$
2n + 3 \text{ logical qubits}
$$

allocated as: an $n$-qubit state register $|x\rangle$, an $(n + 1)$-qubit accumulator register $|b\rangle$ (with one overflow sign bit), $1$ clean modular-reduction ancilla qubit, and $1$ recycled semiclassical QFT control qubit.

**(1) Doubly controlled QFT modular addition.** Using Draper's Fourier-basis constant adder $\Phi(c)$ on the $(n + 1)$-qubit register $|b\rangle$ ($0 \le b < N$, $0 \le c < N$), the doubly controlled modular adder implements

$$
|c_1, c_2\rangle |b\rangle |0\rangle \longmapsto |c_1, c_2\rangle \bigl|(b + c_1 c_2\, c) \bmod N\bigr\rangle |0\rangle
$$

by adding $c$ conditioned on $c_1 c_2 = 1$, subtracting $N$, copying the overflow sign bit to the clean ancilla, conditionally adding back $N$, and restoring the ancilla via inverse addition and comparison against $c$, using $O(n^2)$ exact (or $O(n k_{\max})$ with the approximate QFT, which drops the phase rotations beyond a cutoff $k_{\max}$, in depth $O(n)$) elementary gates.

**(2) Controlled in-place modular multiplication and total Shor cost.** Applying $n$ doubly controlled modular additions of $2^i c \bmod N$ computes $|c_1\rangle |x\rangle |0\rangle \mapsto |c_1\rangle |x\rangle |(c_1 c x) \bmod N\rangle$ (for $0 \le x < N$); swapping the two $n$-qubit registers conditioned on $c_1 = 1$ and uncomputing with $c^{-1} \bmod N$ yields in-place controlled multiplication

$$
|c_1\rangle |x\rangle |0\rangle \longmapsto |c_1\rangle \bigl|c^{c_1} x \bmod N\bigr\rangle |0\rangle
$$

in $O(n^3)$ exact (or $O(n^2 k_{\max})$ with the approximate QFT) gates. Iterating this controlled multiplier for $c = a^{2^k} \bmod N$ ($k = 2n - 1, \dots, 0$) under the single-qubit semiclassical QFT executes Shor's order-finding algorithm on $2n + 3$ qubits in $O(n^4)$ exact gates (or $O(n^3 \lg n)$ gates with the approximate QFT, $k_{\max} = O(\lg n)$, at depth $O(n^3)$; Beauregard 2003, Section 3).

## Depends on

- [Draper quantum Fourier-transform phase adder](draper-qft-phase-adder.md)
- [Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform](semiclassical-single-qubit-iterative-qft.md)
- [Reversible modular multiplication by a constant unit](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/reversible-modular-multiplication-by-a-constant-unit.md)

## Proof depends on

- [Draper quantum Fourier-transform phase adder](draper-qft-phase-adder.md)
- [Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform](semiclassical-single-qubit-iterative-qft.md)
- [Reversible modular multiplication by a constant unit](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/reversible-modular-multiplication-by-a-constant-unit.md)

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185, Sections 2–3. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
