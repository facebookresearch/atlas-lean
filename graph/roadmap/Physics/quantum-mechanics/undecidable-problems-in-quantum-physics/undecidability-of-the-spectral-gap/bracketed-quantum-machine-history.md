# Local history Hamiltonian between two fixed markers

Given a well-formed unidirectional quantum Turing machine $M$ and a positive integer $K$, one can construct a positive semidefinite two-site interaction $h$ with local dimension $d$ depending only on the numbers of symbols and internal states of $M$. For every integer $L\ge K+3$ the open chain $H_L=\sum_{j=1}^{L-1}h_{j,j+1}$ is frustration-free.

There are two distinguished orthonormal local states $|a\rangle,|b\rangle$. Put $V=\operatorname{span}\{|a\rangle,|b\rangle\}^\perp$ in $\mathbb C^d$. On the subspace

$$
\mathbb C|a\rangle\otimes V^{\otimes(L-2)}\otimes\mathbb C|b\rangle
$$

the ground state is unique up to phase and is a history state of $M$ on unary input $L-K-3$ with $L-3$ available tape cells. The uniqueness assertion concerns this restriction, not the entire chain.

## Depends on

- [Well-formed quantum Turing machines](well-formed-quantum-machines.md)
- [Unidirectional quantum Turing machines](unidirectional-quantum-machines.md)
- [Chain Hamiltonian](chain-hamiltonian.md)
- [Is Frustration Free](is-frustration-free.md)
- [History state of a finite computation](clocked-computation-history.md)

## Proof depends on

- [Ground space of unitary propagation on a clock path](propagation-ground-space.md)
- [Gottesman–Irani clock with a reversible counter](six-track-history-clock.md)

## Expansion

Specify the local transition rules for the oscillator, the counter and the computation tracks. Separate the legal clock path from components with an illegal configuration, enforce the unary initial tape and account for padding at either end of a computation.

## Sources

- T. S. Cubitt, D. Perez-Garcia and M. M. Wolf, [*Undecidability of the spectral gap*](https://arxiv.org/pdf/1502.04573v5), Forum of Mathematics, Pi 10 (2022), e14; read in arXiv:1502.04573v5, whose numbering and pages are used: §4, Theorem 32(i)–(iii), pp. 74–75 and §4.1.
