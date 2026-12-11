# Takahashi–Tani–Kunihiro zero-ancilla ripple-carry quantum adder

For every $n \ge 3$, the Takahashi–Tani–Kunihiro circuit implements reversible in-place $n$-bit addition with carry-out on $2n + 1$ qubits (zero ancillas) using $2n - 1$ Toffoli gates.

Let $n \ge 3$ be an integer and let registers $|a\rangle, |b\rangle$ each hold $n$ qubits ($a, b \in \{0, \dots, 2^n - 1\}$).

**(Theorem, Takahashi–Tani–Kunihiro 2010, Section 2).** Over the gate set $\{\mathrm{CNOT}, \mathrm{CCX}\}$ with zero ancilla qubits:

**(1) Zero-ancilla addition with carry-out.** On $2n + 1$ qubits $|a\rangle |b\rangle |z\rangle$, there is an explicit ripple-carry circuit mapping $|a\rangle |b\rangle |z\rangle \mapsto |a\rangle |(a + b) \bmod 2^n\rangle |z \oplus c_n\rangle$ (where $c_n = \lfloor (a + b) / 2^n \rfloor$) using

$$
2n - 1 \text{ Toffoli gates}, \qquad 5n - 5 \text{ CNOT gates}, \qquad 0 \text{ ancilla qubits},
$$

and circuit depth $5n - 3$ (Takahashi–Tani–Kunihiro 2010, Section 2.3).

## Depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)
- [Cuccaro one-ancilla ripple-carry quantum adder](cuccaro-one-ancilla-ripple-carry-quantum-adder.md)

## Proof depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)

## Sources

- Y. Takahashi, S. Tani and N. Kunihiro, *Quantum addition circuits and unbounded fan-out*, Quantum Inf. Comput. 10 (2010), 872–890, Section 2. [https://doi.org/10.26421/QIC10.9-10-12](https://doi.org/10.26421/QIC10.9-10-12)
- T. Häner, M. Roetteler and K. M. Svore, *Factoring using $2n+2$ qubits with Toffoli based modular multiplication*, Quantum Inf. Comput. 17 (2017), 673–684, Section 2. [https://doi.org/10.26421/QIC17.7-8-7](https://doi.org/10.26421/QIC17.7-8-7)
