# The class QCMA of quantum verification with classical witnesses

A promise problem $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of bitstrings is in $\mathrm{QCMA}$ when there are polynomials $m$, $a$ and $s$ and a polynomial-time computable map sending each bitstring $x$ to a list of at most $s(|x|)$ 2-local quantum gates, each well-formed on $|x| + m(|x|) + a(|x|)$ qubits, such that, with the circuit applied to the tensor product of the basis state of $x$, the basis state of a classical witness $w \in \{0,1\}^{m(|x|)}$ and the all-zero state on $a(|x|)$ qubits and accepting when qubit $0$ measures $1$: for $x \in \Pi_{\mathrm{yes}}$ some $w$ makes the circuit accept with probability at least $2/3$, and for $x \in \Pi_{\mathrm{no}}$ every $w$ makes it accept with probability at most $1/3$. It is [QMA for promise problems](../../local-hamiltonian-problem/qmapromise.md) with the witness state restricted to computational basis states.

## Remarks

- The source defines QCMA for languages, with $\Pi_{\mathrm{no}}$ the complement of $\Pi_{\mathrm{yes}}$; this is its promise-problem form.

## Sources

- Scott Aaronson, Greg Kuperberg, "Quantum versus classical proofs and advice", Theory of Computing 3 (2007), 129–157, Definition 2.1 (numbering as in arXiv:quant-ph/0604056); Proceedings of CCC (2007).
