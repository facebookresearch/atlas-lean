# Yao: uniform quantum circuits simulate quantum Turing machines

Yao showed that t steps of a quantum Turing machine on inputs of length n are simulated exactly by a quantum circuit of size polynomial in n and t, built by repeating one fixed local gadget, so polynomial-time quantum Turing machines have polynomial-size, uniformly generated quantum circuits.

**Theorem (Yao, 1993).** Let $M$ be a quantum Turing machine with a finite alphabet and state set. A quantum circuit $K$ with $n$ input wires *$(n, t)$-simulates* $M$ if, for every $x \in \{0,1\}^n$, measuring the output wires of $K$ on input $x$ gives exactly the same distribution as observing the configuration of $M$ (tape cells $-t$ to $t$, state and head position, in a fixed binary encoding) after $t$ steps on input $x$.

(a) For all positive integers $n, t$ there is a quantum circuit $K_{n,t}$ of size polynomial in $n$ and $t$ that $(n, t)$-simulates $M$. Its gates act on at most three wires and are drawn from a finite set $\mathcal{G}_M$ of unitaries depending only on $M$, whose matrix entries are rational functions of the transition amplitudes of $M$.

(b) *Uniformity.* $K_{n,t}$ consists of $t$ copies of a one-step circuit, each a fixed sequence of copies of the gates in $\mathcal{G}_M$ placed along the $2t + 1$ simulated cells, so a description of $K_{n,t}$ (with each gate named by its index in $\mathcal{G}_M$) is computable from $(1^n, 1^t)$ by a deterministic algorithm in time polynomial in $n + t$. In particular, if $M$ runs in time $t(n) \le p(n)$ for a polynomial $p$, then $\{K_{n,p(n)}\}_n$ is a polynomial-size family generated from $1^n$ in time polynomial in $n$, and the acceptance probability of $K_{n,p(n)}$ on $x$ equals that of $M$ on $x$.

The simulation is exact over the machine-dependent gate set $\mathcal{G}_M$. Approximate simulation over a fixed finite universal gate set is a separate statement, not claimed here; it additionally requires effective approximations of the entries of $\mathcal{G}_M$ and a compilation result such as the Solovay–Kitaev theorem.

## Expansion

Only the $2t + 1$ cells within distance $t$ of the start cell can be visited in $t$ steps, so each is encoded in a register holding its tape symbol and a flag (and, at the head, the state). One step of $M$ changes only the registers near the head; Yao constructs a unitary $G$ on the registers of a constant number of neighbouring cells that fixes every configuration in which the head is not at the cell being processed and maps the vectors arising from the head's possible positions to the correct successor superpositions, these being orthonormal by well-formedness. The entries of $G$ are obtained by solving linear equations, hence are rational functions of the transition amplitudes (Lemma 2). Sweeping $G$ across the cells implements one step exactly, and each copy of $G$ is decomposed exactly into $2^{O(\ell)}$ gates on at most three wires with $O(\ell)$ auxiliary wires for an $\ell$-qubit unitary (Theorem 1), which is a constant for fixed $M$. Uniformity is read off from this regular structure: the one-step circuit is the same sweep of copies of $G$ for every step, so writing down $K_{n,t}$ only requires counting cells and steps.

Key unstated prerequisites needed before this node is ready for formalization:

- Quantum Turing machines, their configuration space and the locality of the one-step operator.
- Encoding of the $2t + 1$ reachable cells, and the unitary extension of an isometry defined on a subspace (Lemma 2).
- Exact decomposition of an $\ell$-qubit unitary into gates on at most three wires with auxiliary wires.

## Depends on

- [BQP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)
- [Exact universality of CNOT and single-qubit gates](../../../quantum-foundations/exact-universality-of-cnot-and-single-qubit-gates.md)

## Proof depends on

- [Exact universality of CNOT and single-qubit gates](../../../quantum-foundations/exact-universality-of-cnot-and-single-qubit-gates.md)

## Sources

- A. C.-C. Yao, “Quantum circuit complexity”, *Proceedings of 1993 IEEE 34th Annual Foundations of Computer Science* (1993), 352–361, [doi:10.1109/sfcs.1993.366852](https://doi.org/10.1109/sfcs.1993.366852) (Section 3, definition of $(n, t)$-simulation and Theorem 2; Section 6 for its proof, including Lemma 2; Theorem 1 for the exact decomposition into gates on three wires).
