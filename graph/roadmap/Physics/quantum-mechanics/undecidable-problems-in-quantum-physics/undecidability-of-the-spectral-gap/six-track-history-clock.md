# Gottesman–Irani clock with a reversible counter

In the six-track chain encoding of a quantum Turing machine, each site carries a tuple of six local symbols. The clock register consists of the first three tracks: a sweeping oscillator, the counter head with its internal state, and the digits of a reversible counter in a fixed integer base $\zeta\ge2$. One complete cycle of the sweep corresponds to one increment of the counter. The initial counter tape has a left-end symbol followed by blanks, representing zero.

The other tracks hold the simulated head and state, the quantum tape and a separate tape for padding the evolution after a halt or exhaustion of space.

## Depends on

- [Time evolution of a quantum Turing machine](quantum-turing-machine-evolution.md)
- [System Hilbert](system-hilbert.md)

## Sources

- T. S. Cubitt, D. Perez-Garcia and M. M. Wolf, [*Undecidability of the spectral gap*](https://arxiv.org/pdf/1502.04573v5), Forum of Mathematics, Pi 10 (2022), e14; read in arXiv:1502.04573v5, whose numbering and pages are used: §4, pp. 71–72, §4.1, Figure 5, pp. 75–76, and the counter at (69), p. 86.
