# Preparing code states with concatenated codes

There are constants $p_* > 0$ and $c_0 > 0$ with the following property. Let $V$ be a quantum circuit on $m$ qubits, over a fixed finite universal gate set, that starts from $|0^m\rangle$, and let $0 < p < p_*$ and $\varepsilon > 0$. With $|V|$ the number of [locations](../fault-tolerance-and-threshold/locations-of-a-quantum-circuit.md) of $V$, there is a circuit whose numbers of qubits and of time steps are at most $\operatorname{polylog}(|V|/\varepsilon)$ times those of $V$ and which, under a [local stochastic error model](../fault-tolerance-and-threshold/local-stochastic-error-model.md) with bound $p$ and with noiseless classical computation, outputs $m$ physical qubits in the state $V|0^m\rangle$ followed by an error which, outside an event of probability at most $\varepsilon$, is local stochastic with parameter $c_0\,p$.

For a block of a quantum LDPC code of length $n$ this is used with a circuit $V$ of size polynomial in $n$ that prepares an encoded state or an encoded resource state for [gate teleportation](../fault-tolerant-gates/gate-teleportation.md). The number of extra qubits is then $n\operatorname{polylog}(n/\varepsilon)$ for each state prepared at the same time.

## Expansion

A good expansion first checks the statement against Sections 6 and 7 of Gottesman's paper and against Lemma 11 of the paper of Fawzi, Grospellier and Leverrier, both cited below. It then adds and links pages for:

- the simulation of $V$ on blocks of a [concatenated code](../fault-tolerance-and-threshold/concatenated-quantum-code.md) by the threshold theorem;
- a decoding circuit that turns a block of the concatenated code into one physical qubit level by level, with a failure probability bounded by a constant times $p$, since the failure probabilities of the levels are summable;
- the local stochastic bound for the errors of the $m$ decoded qubits together.

## Depends on

- [Local stochastic error model](../fault-tolerance-and-threshold/local-stochastic-error-model.md)
- [Locations of a quantum circuit](../fault-tolerance-and-threshold/locations-of-a-quantum-circuit.md)

## Proof depends on

- [The threshold theorem](../fault-tolerance-and-threshold/threshold-theorem.md)
- [Concatenated quantum code](../fault-tolerance-and-threshold/concatenated-quantum-code.md)

## Sources

- D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, Quantum Inf. Comput. 14 (2014), 1338–1371, Section 6, for the simulation with concatenated codes, its level-by-level decoding and its size, and Section 7, in the proof of Theorem 1, for the failure probability and the local stochastic noise after decoding (not read; unverified). <https://doi.org/10.26421/QIC14.15-16-5>
- O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance with quantum expander codes*, Proc. 59th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2018), 743–754, <https://doi.org/10.1109/FOCS.2018.00076>, in the numbering of arXiv:1808.03821v1, Section 2.5, Lemma 11, which states the same lemma and credits it to Gottesman (not read; unverified).
