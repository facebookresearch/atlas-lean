# Matrix action of a well-formed gate

Let $N$ be a number of qubits and $g$ an encoded gate on qubits $i<j<N$ whose
$4\times4$ entry matrix $U$ satisfies $U^*U=I$. For a basis index $0\le s<2^N$,
write $s_k$ for bit $k$ of $s$, counting from the least significant bit at $0$.
Let $r(s)$ list the remaining bits in increasing order of position. The permutation
matrix $P$ sends the basis vector $e_s$ to $e_{(s_i,s_j)}\otimes e_{r(s)}$, with
the pairs ordered $00,01,10,11$.

For every $\psi\in\mathbb C^{2^N}$, [applying $g$](../time-and-space-complexity-classes/apply-gate.md)
to $\psi$ gives $G\psi$, where the [full gate matrix](gate-unitarity.md) in these
coordinates is $G=P^{-1}(U\otimes I_{2^{N-2}})P$. Here $I_{2^{N-2}}$ is the
identity on the remaining qubits.
