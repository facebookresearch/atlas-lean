# Knill–Laflamme–Milburn: efficient quantum computation with linear optics

Knill, Laflamme and Milburn showed that single-photon sources, passive linear optics, photodetectors and classical feed-forward suffice for scalable quantum computation: teleportation-based nondeterministic gates succeed with probability approaching one at polynomial cost.

**Theorem (Knill–Laflamme–Milburn, 2001).** Encode qubits in the dual-rail representation of single photons in pairs of optical modes. Using only single-photon sources, passive linear optical elements (beam splitters and phase shifters), photon-number-resolving detectors and classical feed-forward of detection outcomes to later optical elements, the following holds: for every $\varepsilon > 0$, a controlled-sign gate on two dual-rail qubits can be implemented with success probability at least $1 - \varepsilon$, heralded by the detector outcomes, using a number of ancilla photons and optical elements polynomial in $1/\varepsilon$; consequently every polynomial-size quantum circuit can be simulated with polynomial overhead, and with error correction against the heralded gate failures the scheme is scalable.

## Expansion

A nondeterministic nonlinear-sign gate on one mode, succeeding with probability $1/4$, is built from beam splitters, two ancilla modes and postselected photon counts; two of them give a controlled-sign gate with probability $1/16$. Gate teleportation moves this nondeterminism into ancilla preparation: a teleporter built from an entangled state of $n$ photons in $2n$ modes, measured by a Fourier-transform interferometer, succeeds with probability $n/(n+1)$, and its failures are heralded and correctable by encoding.

Key unstated prerequisites needed before this node is ready for formalization:

- Bosonic modes, linear optical networks as unitary transformations of creation operators, and photon counting.
- Postselected nonlinear-sign gates and their success probabilities.
- Gate teleportation and heralded error correction of teleportation failures.

## Depends on

- [Gate teleportation](../../../quantum-error-correction/fault-tolerant-gates/gate-teleportation.md)
- [Quantum teleportation](../../../quantum-foundations/quantum-teleportation.md)

## Proof depends on

- [Gate teleportation](../../../quantum-error-correction/fault-tolerant-gates/gate-teleportation.md)
- [Quantum teleportation](../../../quantum-foundations/quantum-teleportation.md)

## Sources

- E. Knill, R. Laflamme and G. J. Milburn, “A scheme for efficient quantum computation with linear optics”, *Nature* 409(6816) (2001), 46–52, [doi:10.1038/35051009](https://doi.org/10.1038/35051009) (main result, stated in the abstract and the opening of the paper).
