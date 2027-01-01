# No cloning or broadcasting of distinct nonorthogonal pure states

Let $A$ and $B$ be copies of a nonzero finite-dimensional complex Hilbert space $H$. For
unit vectors $\psi_0,\psi_1\in H$ with $0<|\langle\psi_0,\psi_1\rangle|<1$, put
$\rho_s=|\psi_s\rangle\langle\psi_s|$ for $s\in\{0,1\}$.

No quantum channel $\Phi$ from operators on $A$ to operators on $A\otimes B$ can clone
both states, meaning $\Phi(\rho_s)=\rho_s\otimes\rho_s$ for both $s$. Nor can a single
such channel broadcast them both, meaning that for each $s$ the two reduced states of
$\Phi(\rho_s)$ are both $\rho_s$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Broadcasting by a quantum channel](broadcasting.md)

## Proof depends on

- [Cloning criterion for two density operators](../mixed-state-cloning-criterion.md)
- [A pure state has only one broadcast output](pure-output.md)

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, *Noncommuting mixed states
  cannot be broadcast*, Physical Review Letters 76 (1996), 2818–2821. Version read:
  [arXiv:quant-ph/9511010v1](https://arxiv.org/abs/quant-ph/9511010v1), p. 2, second paragraph;
  p. 3, criteria following Eq. (2); p. 4, properties following Eq. (4); p. 7, Eq. (18) and
  the following paragraph.
- H. Barnum, J. Barrett, M. Leifer and A. Wilce, *A Generalized No-Broadcasting Theorem*,
  Physical Review Letters 99 (2007), 240501. Version read:
  [arXiv:0707.0620v1](https://arxiv.org/abs/0707.0620v1), p. 1, opening two paragraphs,
  and p. 3, paragraph before Theorem 3.
