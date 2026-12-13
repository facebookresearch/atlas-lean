# Window sizing and $O(n^3 / \log^2 n)$ Toffoli count for windowed modular exponentiation

Choosing exponent and multiplicand window widths $c_e, c_m = \Theta(\log n)$ with $2^{c_e + c_m} = \Theta(n)$ balances QROM lookup cost against ripple-carry addition cost, reducing the Toffoli count of $O(n)$-qubit schoolbook modular exponentiation from $\Theta(n^3)$ to $O(n^3 / \log^2 n)$.

Consider windowed modular exponentiation for an $n$-bit odd modulus $N$ ($n \ge 4$) and an $m$-bit exponent ($m = \Theta(n)$) using window widths $c_e, c_m \ge 1$, QROM unary-iteration lookups of size $2^{c_e + c_m}$, and linear-cost ($O(n)$ Toffoli) modular additions (for example, using Montgomery representation or coset representation to amortize modular reductions; Gidney–Ekerå 2021, Section 2).

**(Theorem, Gidney–Ekerå 2021, Section 2).**

**(1) Toffoli count of windowed arithmetic.** The $\lceil m / c_e \rceil$ windowed multiplications each perform $2 \lceil n / c_m \rceil$ uncontrolled lookup additions; each lookup has Toffoli count $2^{c_e + c_m}$, each $n$-bit addition (Cuccaro et al.'s adder) has Toffoli count $2n$, and uncomputing each lookup by measurement-based uncomputation has Toffoli count $2\sqrt{2^{c_e + c_m}}$. The leading term of the Toffoli count is $2 m n (2n + 2^{c_e + c_m}) / (c_e c_m)$.

**(2) Window choice.** Setting $c_e = c_m = \tfrac{1}{2}\lg n$ gives a Toffoli count with leading term $24 m n^2 / \lg^2 n$, using $3n + O(\lg n)$ logical qubits.

## Depends on

- [Windowed modular multiplication and exponentiation](windowed-modular-multiplication-and-exponentiation.md)
- [Quantum read-only memory (QROM) unary-iteration table lookup](qrom-unary-iteration-table-lookup.md)
- [Gidney $4n - 4$ $T$-gate ripple-carry quantum adder](gidney-4n-t-ripple-carry-quantum-adder.md)

## Proof depends on

- [Windowed modular multiplication and exponentiation](windowed-modular-multiplication-and-exponentiation.md)
- [Quantum read-only memory (QROM) unary-iteration table lookup](qrom-unary-iteration-table-lookup.md)
- [Gidney $4n - 4$ $T$-gate ripple-carry quantum adder](gidney-4n-t-ripple-carry-quantum-adder.md)

## Sources

- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433, Section 2. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
