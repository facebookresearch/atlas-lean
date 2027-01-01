# Entanglement fidelity and Bures distance between quantum channels

**Definition.** Let $\mathcal N$ and $\mathcal M$ be [quantum channels](../../quantum-operations/quantum-channel.md) from operators on a finite-dimensional complex Hilbert space $A$ to operators on a finite-dimensional complex Hilbert space $B$, and let $f(\sigma,\tau) = \operatorname{Tr}\sqrt{\sqrt\sigma\,\tau\,\sqrt\sigma}$ be the [fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md) of positive semidefinite operators. For a density operator $\rho$ on $A$ and a [purification](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md) $|\psi\rangle \in A \otimes A$ of $\rho$:

- the *entanglement fidelity* of $\mathcal N$ and $\mathcal M$ at $\rho$ is $F_\rho(\mathcal N,\mathcal M) = f\big((\mathcal N\otimes\mathrm{id})(|\psi\rangle\langle\psi|),\ (\mathcal M\otimes\mathrm{id})(|\psi\rangle\langle\psi|)\big)$;
- the *worst-case entanglement fidelity* is $F(\mathcal N,\mathcal M) = \min_\rho F_\rho(\mathcal N,\mathcal M)$, the minimum over all density operators $\rho$ on $A$;
- the *Bures distance* at $\rho$ is $d_\rho(\mathcal N,\mathcal M) = \sqrt{1 - F_\rho(\mathcal N,\mathcal M)}$, and the *worst-case Bures distance* is $d(\mathcal N,\mathcal M) = \max_\rho d_\rho(\mathcal N,\mathcal M) = \sqrt{1 - F(\mathcal N,\mathcal M)}$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 1 (p. 2), the source notes that any purification of $\rho$ may be used.

## Sources

- Cédric Bény and Ognyan Oreshkov, "General conditions for approximate quantum error correction and near-optimal recovery channels", *Physical Review Letters* 104, 120501 (2010), doi:[10.1103/PhysRevLett.104.120501](https://doi.org/10.1103/PhysRevLett.104.120501) (not read; unverified); read in arXiv:0907.5391v4, <https://arxiv.org/abs/0907.5391v4>, whose equation numbers and page numbers are used: p. 2, the definition of $F_\rho$, with the remark in the proof of Theorem 1 that any purification may be used, and Eq. (2); p. 3, the Bures distance and Eq. (5).
