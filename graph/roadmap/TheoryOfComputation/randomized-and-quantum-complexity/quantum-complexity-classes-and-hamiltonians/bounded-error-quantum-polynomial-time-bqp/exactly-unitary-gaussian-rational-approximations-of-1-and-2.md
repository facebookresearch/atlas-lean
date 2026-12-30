# Exactly unitary Gaussian-rational approximations of 1- and 2-qubit gates

This node collects the existence of exactly unitary matrices with Gaussian-rational entries close to given one- and
two-qubit gates.

## Expansion

The following density bounds are needed for each real $0 < \varepsilon < 1$:

1. **One-qubit gates.** For every $U \in U(2)$, there is an exactly unitary matrix with entries in
   $\mathbb{Q}(i)$ within $\varepsilon$ of $U$ in operator norm. This includes the Hadamard gate and the
   phase gates $\operatorname{diag}(1,e^{2\pi i/2^k})$ for integers $k \ge 0$.
2. **Controlled phases.** The same approximation bound holds for
   $\operatorname{diag}(1,1,1,e^{i\theta})$ for every real $\theta$.

In both cases the approximant must also have entry bit length $O(\log(1/\varepsilon))$ as
$\varepsilon \to 0$, counting the bits of the real and imaginary parts together.

## Depends on

- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [The Hadamard matrix](exact-gaussian-rational-quantum-gates/hadamard.md)
- [Controlled phase on $n$ qubits](../../../../QuantumInformation/quantum-operations/quantum-fourier-transform/controlled-phase.md)
- [Encoding of a Gaussian rational](exact-gaussian-rational-quantum-gates/gauss-rat-enc.md)
- [Bit size of a rational](../../../../ComputerScience/program-logics-and-verification/termination-analysis/ranking-functions-for-linear-loops/rat-bit-size.md)

## Proof depends on

- [Unitarity of a diagonal matrix](diagonal-mem-unitary.md)
- [Characterization of $\mathrm{SU}(2)$](../../../../GroupTheory/linear-groups/the-special-unitary-group-su-2/mem-special-unitary-group-fin-two-iff.md)
- [Stereographic snap lands on the unit sphere](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/sum-sq-stereo-snap.md)
- [Rational snapping to the circle is within $3\delta$](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/dist-snap-le-circle.md)
- [Rational snapping on the three-sphere](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/dist-snap-le-three-sphere.md)
- [Schur's test for the $\ell^2$ operator norm of a matrix](../../../../Analysis/operator-theory/integral-and-multiplication/schur-test/norm-matrix-l2-le.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §2.2 (approximate universality of gate sets; background, not a statement of this construction). <https://arxiv.org/pdf/1907.09415v6>
