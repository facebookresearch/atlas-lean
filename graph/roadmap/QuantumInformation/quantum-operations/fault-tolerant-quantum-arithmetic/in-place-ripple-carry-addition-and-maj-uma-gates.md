# In-place ripple-carry addition and MAJ/UMA reversible gates

In-place reversible $n$-bit addition maps $|c_0, a, b, z\rangle$ to $|c_0, a, (a + b + c_0) \bmod 2^n, z \oplus c_n\rangle$ over $\{\mathrm{CNOT}, \mathrm{CCX}\}$; its ripple-carry realization composes three-qubit majority ($\mathrm{MAJ}$) and unmajority-and-add ($\mathrm{UMA}$) gadgets using one Toffoli and two CNOTs each.

Let $n \ge 1$ be an integer and represent integers $a, b \in \{0, \dots, 2^n - 1\}$ in little-endian binary as $a = \sum_{i=0}^{n-1} a_i 2^i$ and $b = \sum_{i=0}^{n-1} b_i 2^i$.

**(1) Reversible in-place $n$-bit addition contract.** Given a carry-in qubit $c_0 \in \{0, 1\}$, two $n$-qubit input registers $|a\rangle, |b\rangle$, and an optional carry-out target qubit $|z\rangle$, the *in-place $n$-bit adder* is the permutation unitary on $2n + 2$ qubits acting on computational basis states by

$$
\mathrm{ADD}_n : |c_0\rangle |a\rangle |b\rangle |z\rangle \longmapsto |c_0\rangle |a\rangle |(a + b + c_0) \bmod 2^n\rangle |z \oplus c_n\rangle,
$$

where $c_n = \lfloor (a + b + c_0) / 2^n \rfloor \in \{0, 1\}$ is the high-order carry bit and $c_{i+1} = \operatorname{maj}(c_i, a_i, b_i) = (a_i \wedge b_i) \oplus (c_i \wedge (a_i \oplus b_i))$ for $0 \le i < n$.

**(2) Three-qubit $\mathrm{MAJ}$ and $\mathrm{UMA}$ gadgets.** On three qubits $(c_i, b_i, a_i)$, define the *majority gate* $\mathrm{MAJ}$ and *unmajority-and-add gate* $\mathrm{UMA}$ by the three-gate sequences (written right-to-left in operator order)

$$
\mathrm{MAJ}(c_i, b_i, a_i) := \mathrm{CCX}_{c_i, b_i \to a_i} \circ \mathrm{CNOT}_{a_i \to c_i} \circ \mathrm{CNOT}_{a_i \to b_i},
$$

$$
\mathrm{UMA}(c_i, b_i, a_i) := \mathrm{CNOT}_{c_i \to b_i} \circ \mathrm{CNOT}_{a_i \to c_i} \circ \mathrm{CCX}_{c_i, b_i \to a_i}.
$$

Directly evaluating on every $(c_i, b_i, a_i) \in \{0, 1\}^3$ verifies

$$
\mathrm{MAJ}|c_i, b_i, a_i\rangle = |c_i \oplus a_i,\; b_i \oplus a_i,\; c_{i+1}\rangle, \qquad \mathrm{UMA}|c_i \oplus a_i,\; b_i \oplus a_i,\; c_{i+1}\rangle = |c_i,\; s_i,\; a_i\rangle,
$$

where $s_i = a_i \oplus b_i \oplus c_i$ is the $i$-th sum bit and $c_{i+1} = \operatorname{maj}(c_i, a_i, b_i)$ is the $(i + 1)$-th carry bit.

## Depends on

- [Reversible modular adder](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/reversible-modular-adder.md)

## Proof depends on

- [Reversible modular adder](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/reversible-modular-adder.md)

## Sources

- Y. Takahashi, S. Tani and N. Kunihiro, *Quantum addition circuits and unbounded fan-out*, Quantum Inf. Comput. 10 (2010), 872–890, Section 2. [https://doi.org/10.26421/QIC10.9-10-12](https://doi.org/10.26421/QIC10.9-10-12)
- C. Gidney, *Halving the cost of quantum addition*, Quantum 2 (2018), 74, Section 1. [https://doi.org/10.22331/q-2018-06-18-74](https://doi.org/10.22331/q-2018-06-18-74)
- T. Häner, M. Roetteler and K. M. Svore, *Factoring using $2n+2$ qubits with Toffoli based modular multiplication*, Quantum Inf. Comput. 17 (2017), 673–684, Section 2. [https://doi.org/10.26421/QIC17.7-8-7](https://doi.org/10.26421/QIC17.7-8-7)
