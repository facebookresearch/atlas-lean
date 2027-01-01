# IP is contained in QIP

Every language with a classical interactive proof belongs to $\mathsf{QIP}$:
$\mathsf{IP} \subseteq \mathsf{QIP}$. In particular, the soundness bound of $1/3$ in the
quantum proof must hold against every quantum prover, not just those sending classical replies.

## Depends on

- [The class IP](../../complexity-classes/time-and-space-complexity-classes/ip.md)
- [QIP for decision problems](qip-for-decision-problems.md)

## Proof depends on

- [Interactive-proof game](../../complexity-classes/time-and-space-complexity-classes/ipgame.md)
- [Quantum interaction semantics](quantum-interaction-semantics.md)
- [Quantum provers against a classical verifier](quantum-provers-against-a-classical-verifier.md)
- [Polynomial-time maps have circuits generated in polynomial time](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/circuit-satisfiability/polynomial-time-maps-have-circuits-generated-in-polynomial-time.md), for the verifier's message and decision functions
- [Value of a gate](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/circuit-satisfiability/gate-value.md), for those circuits
- [Evaluating a circuit](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/circuit-satisfiability/eval-circuit.md), for those circuits
- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md), for the verifier's functions
- [Encoding function of a bitstring encoding](../../complexity-classes/the-classes-p-np-and-conp/bit-encode.md), for the arguments and values of the verifier's functions
- [Self-delimiting form of a bitstring](../../complexity-classes/the-classes-p-np-and-conp/delimit.md), for the encodings of pairs and lists
- [Functions computable in polynomial time by multi-stack machines are closed under composition](../../turing-machines/multi-tape-and-multi-stack/composition-of-multi-stack-machines/tm2-computable-in-poly-time-comp.md), for passing between message blocks and the arguments of the verifier's functions
- [Reversible simulation of classical circuits](bounded-error-quantum-polynomial-time-bqp/reversible-simulation-of-classical-circuits.md), for the verifier's classical computations
- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md), for NOT and CNOT from the verifier's gate set
- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md), for dephasing by copying and discarding

## Sources

- John Watrous, [*Quantum Computational Complexity*](https://arxiv.org/abs/0804.3401v1),
  arXiv:0804.3401v1 (2008), §VI.1, pp. 25–26 (thresholds and prover quantifiers), and
  §VI.2, p. 26, opening paragraph (simulation of classical proofs).
- Thomas Vidick and John Watrous, [*Quantum Proofs*](https://arxiv.org/abs/1610.01664v1),
  *Foundations and Trends in Theoretical Computer Science* 11(1–2) (2015), arXiv:1610.01664v1,
  §4.1.3, pp. 73–74, Definition 4.1 and (4.9)–(4.10) (inclusion with the same bounds).
