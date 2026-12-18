# Aaronson–Beigi–Drucker–Fefferman–Shor: 3SAT with $\tilde O(\sqrt{n})$ unentangled logarithmic witnesses

Aaronson, Beigi, Drucker, Fefferman and Shor gave a protocol in which roughly the square root of $n$ unentangled quantum witnesses of logarithmic size convince a verifier that an $n$-clause 3SAT instance is satisfiable, with perfect completeness and constant soundness.

**Theorem (Aaronson–Beigi–Drucker–Fefferman–Shor, 2009).** There is a quantum verifier running in polynomial time which, given a 3SAT instance $\varphi$ of size $n$ and $k = \sqrt{n}\,\mathrm{polylog}(n)$ unentangled quantum witnesses $|\psi_1\rangle \otimes \cdots \otimes |\psi_k\rangle$, each on $O(\log n)$ qubits, accepts with probability $1$ for suitable witnesses if $\varphi$ is satisfiable, and accepts with probability at most a constant $c < 1$ for all product witnesses if $\varphi$ is unsatisfiable. A single witness of $O(\log n)$ qubits, by contrast, gives a verifier no power beyond $\mathrm{BQP}$ (Marriott–Watrous).

## Expansion

Each witness is meant to be a uniform superposition over assignments to variables of a PCP-encoded instance (a 2-out-of-4 or Dinur-type PCP with $\tilde O(n)$ constraints). The verifier runs, on random witnesses, a uniformity test based on swap tests and on measuring in a Fourier basis, and a satisfiability test that measures and checks a random constraint; unentanglement plus the birthday paradox ensures that among $\tilde O(\sqrt{n})$ witnesses two measured outcomes collide on related variables. Soundness analysis bounds the acceptance probability of non-uniform or inconsistent product witnesses.

Key unstated prerequisites needed before this node is ready for formalization:

- The PCP theorem with quasi-linear size (Dinur), giving constant-gap 2CSP instances.
- Swap tests, uniformity tests and their soundness against product witnesses.
- Birthday-paradox collision bounds for $\tilde O(\sqrt{n})$ samples.

## Depends on

- [QMA for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)

## Proof depends on

- [QMA for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)

## Sources

- S. Aaronson, S. Beigi, A. Drucker, B. Fefferman and P. Shor, “The power of unentanglement”, *Theory of Computing* 5(1) (2009), 1–42, [doi:10.4086/toc.2009.v005a001](https://doi.org/10.4086/toc.2009.v005a001) (main theorem, stated in Section 1).
