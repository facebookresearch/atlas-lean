# Basis action of the five encoded Toffoli gates

Let $N\ge 3$ be an integer and $a,b,c$ pairwise distinct positions in an $N$-qubit register, numbered from $0$ to $N-1$, in any order. For an integer $0\le s<2^N$ write $s_q=\lfloor s/2^q\rfloor\bmod 2$ for bit $q$ and let $|s\rangle$ be the vector with amplitude $1$ at $s$ and $0$ elsewhere.

Write $C_{u,v}(U)$ for the encoded gate that applies $U$ to bit $v$ when bit $u$ is $1$ and acts as the identity otherwise. It stores the two positions in increasing order, with the control on the first position if $u<v$ and on the second otherwise. Set

$$
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
V=\tfrac12\begin{pmatrix}1+i&1-i\\1-i&1+i\end{pmatrix}.
$$

Applying the five gates to $|s\rangle$ in the order

$$
C_{b,c}(V),\quad C_{a,b}(X),\quad C_{b,c}(V^*),\quad C_{a,b}(X),\quad C_{a,c}(V)
$$

gives exactly $|s\mathbin{\oplus}(s_a s_b 2^c)\rangle$, where $V^*$ is the conjugate transpose and $\oplus$ is bitwise XOR. Thus only bit $c$ can change, and it flips precisely when both controls are $1$. There is no phase factor or extra work qubit.

## Related topics

- [The five-gate Toffoli construction](toffoli-gates.md)
- [The five Toffoli gates are well formed](toffoli-gates-well-formed.md)
- [Applying a 2-local gate to a state](../../../../complexity-classes/time-and-space-complexity-classes/apply-gate.md)
- [Applying a quantum circuit to a state](../../../../complexity-classes/time-and-space-complexity-classes/apply-circuit.md)
- [A doubly controlled unitary from controlled square roots](../../../../../QuantumInformation/quantum-error-correction/universal-gate-sets/doubly-controlled-unitary-from-a-square-root.md)
- [Clean-ancilla ladder](../mcnot-ladder.md), construction for multiply controlled NOT with zero-initialized work qubits
- [Basis states:](../apply-circuit-mcnot-gates-single.md) action on basis vectors with all work bits initially zero
- [Ancillas return to `0`:](../apply-circuit-mcnot-gates-eq-zero-of-anc.md) restoration of the clean work qubits
- [Gate count:](../mcnot-gates-length.md) length of the encoded gate list

## Sources

- A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator, J. Smolin and H. Weinfurter, *Elementary gates for quantum computation*, Phys. Rev. A 52 (1995), 3457 (not read; unverified); arXiv:quant-ph/9503016v1, Lemma 6.1 and the following identity, pp. 14–15, with $U=X$. The linked theorem gives the basis action for the encoded gates on arbitrary distinct positions.
