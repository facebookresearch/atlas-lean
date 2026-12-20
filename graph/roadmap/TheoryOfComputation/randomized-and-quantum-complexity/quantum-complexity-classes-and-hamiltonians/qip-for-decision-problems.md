# QIP for decision problems

A language $L \subseteq \{0,1\}^*$ belongs to $\mathsf{QIP}$ exactly when there are a message count
$m : \mathbb{N} \to \mathbb{N}$ and a single uniform family of quantum verifier circuits with
the following properties. The count is polynomially bounded in the effective sense: a deterministic
polynomial-time machine maps $1^n$ to $1^{m(n)}$.

On a common input $x$ of length $n$, the verifier takes $\lfloor m(n)/2\rfloor+1$ turns.
A deterministic algorithm, given $1^n$ and the turn index, produces the corresponding circuit
description in time polynomial in $n$. The gates are Toffoli, Hadamard, the phase shift
$\operatorname{diag}(1,i)$, preparation of a zero qubit and discarding a qubit.

The verifier and a single prover alternate, exchanging $m(n)$ messages of polynomially many
qubits and keeping their respective memories private. The prover may apply arbitrary quantum
channels to its message and finite private registers, with no computational restriction.
The verifier receives the last message: for a positive even count the verifier sends first,
and for an odd count the prover does. With zero messages only the verifier's one circuit runs.
In all cases the verifier finishes by measuring its output qubit in the computational basis.

Write $p(x,P)$ for the probability of the accepting measurement outcome against a compatible
prover strategy $P$. The same verifier must satisfy both conditions:

- For each $x \in L$, there is a $P$ with $p(x,P) \ge 2/3$.
- For each $x \notin L$ and every $P$, one has $p(x,P) \le 1/3$.

These two cases cover all input strings. For the promise-problem version with a prescribed
message bound, see [message-bounded QIP](../interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/quantum-interactive-proofs-in-polynomial-space/message-bounded-quantum-interactive-proof-classes.md).

## Depends on

- [Decision problems](../../complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Quantum channel](../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Quantum interaction semantics](quantum-interaction-semantics.md)
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Sources

- John Watrous, [*Quantum Computational Complexity*](https://arxiv.org/abs/0804.3401v1),
  arXiv:0804.3401v1 (2008), §VI.1, pp. 25–26 (Figure 11 and the definition of QIP), and
  §VI.2, p. 27 (zero messages). See §II.1, p. 3 for languages as total promise problems and
  the convention for polynomial bounds, §II.2, p. 6 and §III.2, p. 8 for operations and
  gates, and §IV.1, pp. 12–13 (Definition 2 and the output measurement).
- Thomas Vidick and John Watrous, [*Quantum Proofs*](https://arxiv.org/abs/1610.01664v1),
  *Foundations and Trends in Theoretical Computer Science* 11(1–2) (2015), arXiv:1610.01664v1,
  §4.1.1, pp. 68–69 (turn order and private registers).
