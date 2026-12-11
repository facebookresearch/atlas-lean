# Quantum PCP by proof verification

For every language $L$ in QMA, is there a polynomial-time quantum verifier that needs to access only a constant number of qubits of a polynomial-size quantum witness? More precisely, on classical input $x$ the verifier receives access to a witness on $p(|x|)$ qubits for some polynomial $p$. It accesses at most $q$ witness qubits, where $q$ is independent of the input length. For some constant error bound $\delta<1/2$, it must satisfy both conditions:

- If $x\in L$, some witness makes the verifier accept with probability at least $1-\delta$.
- If $x\notin L$, every witness makes the verifier accept with probability at most $\delta$.

The query bound is on the qubits the verifier accesses, not on the number of qubits in the witness. Aharonov, Arad and Vidick pose the existence of this verifier as a conjecture.

## Depends on

- [QMA for promise problems](../qmapromise.md)

## Proof depends on

None.

## Sources

- D. Aharonov, I. Arad and T. Vidick, [*The Quantum PCP Conjecture*](https://arxiv.org/abs/1309.7495v1) (2013), §1.2, Definition 1.2 and Conjecture 1.4.
