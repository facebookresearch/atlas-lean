# Bremner–Jozsa–Shepherd: classical sampling of IQP circuits would collapse the polynomial hierarchy

Bremner, Jozsa and Shepherd showed that if the output distributions of commuting (IQP) quantum circuits could be sampled classically in polynomial time to within a small multiplicative error, then postselected BPP would equal PP and the polynomial hierarchy would collapse to its third level.

**Theorem (Bremner–Jozsa–Shepherd, 2011).** An IQP circuit on $n$ qubits applies $H^{\otimes n}$, then a polynomial-size circuit of gates diagonal in the computational basis, then $H^{\otimes n}$, to $|0^n\rangle$, and measures all qubits. Suppose that for some constant $c$ with $1 \le c < \sqrt{2}$ there is a classical randomized polynomial-time algorithm that, given an IQP circuit, samples from a distribution $q$ on $\{0,1\}^n$ satisfying $\frac{1}{c} p(x) \le q(x) \le c \, p(x)$ for all $x$, where $p$ is the circuit's output distribution. Then $\mathrm{PostBPP} = \mathrm{PP}$, and consequently the polynomial hierarchy collapses to its third level, $\mathrm{PH} \subseteq \Delta_3^{\mathrm{p}}$.

## Expansion

Postselected IQP circuits can simulate postselected universal circuits, via gadgets implementing Hadamard gates by teleportation onto ancillas whose outcomes are postselected; hence $\mathrm{PostIQP} = \mathrm{PostBQP} = \mathrm{PP}$ by Aaronson's theorem. A multiplicative-error classical sampler would give $\mathrm{PostIQP} \subseteq \mathrm{PostBPP}$, since postselection preserves multiplicative closeness and $c < \sqrt 2$ keeps the bounded-error gap. Then $\mathrm{PP} = \mathrm{PostBPP} \subseteq \mathrm{BPP}^{\mathrm{NP}}$, and Toda's theorem collapses the hierarchy.

Key unstated prerequisites needed before this node is ready for formalization:

- Postselected complexity classes and Aaronson's theorem $\mathrm{PostBQP} = \mathrm{PP}$.
- Hadamard gadgets for simulating universal circuits by postselected IQP circuits.
- Toda's theorem and the inclusion $\mathrm{PostBPP} \subseteq \mathrm{BPP}^{\mathrm{NP}}$.

## Depends on

- [BQP is contained in PP](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pp.md)
- [Tableau simulation of Clifford circuits](../../../quantum-error-correction/clifford-group/tableau-simulation-of-clifford-circuits.md)

## Proof depends on

- [BQP is contained in PP](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pp.md)
- [Tableau simulation of Clifford circuits](../../../quantum-error-correction/clifford-group/tableau-simulation-of-clifford-circuits.md)

## Sources

- M. J. Bremner, R. Jozsa and D. J. Shepherd, “Classical simulation of commuting quantum computations implies collapse of the polynomial hierarchy”, *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 467(2126) (2011), 459–472, [doi:10.1098/rspa.2010.0301](https://doi.org/10.1098/rspa.2010.0301) (main theorem, stated in Section 1 (with the Hadamard gadget construction in the body)).
