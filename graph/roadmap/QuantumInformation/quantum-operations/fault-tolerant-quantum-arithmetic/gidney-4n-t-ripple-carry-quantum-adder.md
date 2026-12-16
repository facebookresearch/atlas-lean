# Gidney $4n - 4$ $T$-gate ripple-carry quantum adder

Replacing each carry compute–uncompute Toffoli pair with Gidney's temporary logical-AND gadget implements reversible in-place $n$-bit addition ($n \ge 2$) using $n$ ancillae and exactly $4n - 4$ $T$-gates, halving the $8n + O(1)$ $T$-count of earlier adders.

Let $n \ge 2$ be an integer and let $|a\rangle, |b\rangle$ be $n$-qubit registers.

**(Theorem, Gidney 2018, Section 3).** Over Clifford+$T$ with intermediate Pauli measurements and classically controlled Clifford corrections:

**(1) Exact $4n - 4$ $T$-count modulo $2^n$.** There is an in-place carry-ripple circuit computing $|a\rangle |b\rangle |0\rangle^{\otimes (n-1)} \mapsto |a\rangle |(a + b) \bmod 2^n\rangle |0\rangle^{\otimes (n-1)}$ using

$$
n - 1 \text{ temporary logical-AND pairs}, \qquad 4n - 4 \text{ } T\text{-gates}, \qquad n \text{ ancillae},
$$

and measurement depth $2n - 2$ (Gidney 2018, Fig. 1).

**(2) Carry-out and controlled addition variants.** Adding a single external control qubit $|q\rangle$ computes $|q\rangle |a\rangle |b\rangle \mapsto |q\rangle |a\rangle |(b + q a) \bmod 2^n\rangle$ using $8n + O(1)$ $T$-gates (Gidney 2018, Section 3).

## Depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)
- [Cuccaro one-ancilla ripple-carry quantum adder](cuccaro-one-ancilla-ripple-carry-quantum-adder.md)

## Proof depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)
- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)

## Sources

- C. Gidney, *Halving the cost of quantum addition*, Quantum 2 (2018), 74, Section 3. [https://doi.org/10.22331/q-2018-06-18-74](https://doi.org/10.22331/q-2018-06-18-74)
