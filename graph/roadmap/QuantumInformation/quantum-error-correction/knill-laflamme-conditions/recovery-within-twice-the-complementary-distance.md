# Recovery within twice the distance of the complementary channel to its projection

**Theorem (Bény and Oreshkov).** Let $\mathcal N$ and $\mathcal M$ be quantum channels from operators on a finite-dimensional complex Hilbert space $A$ to operators on finite-dimensional complex Hilbert spaces $B$ and $B'$, let $\widehat{\mathcal N}$ be [complementary](../../quantum-shannon-theory/quantum-channel-capacities/coherent-information-and-complementary-channel.md) to $\mathcal N$, and let $\widehat{\mathcal M}$ be complementary to $\mathcal M$ with environment $A$, so that $\widehat{\mathcal M}$ maps operators on $A$ to operators on $A$. If $\widehat{\mathcal M}\widehat{\mathcal M} = \widehat{\mathcal M}$, then

$$
\tfrac12\, d(\widehat{\mathcal N},\widehat{\mathcal N}\widehat{\mathcal M}) \le \min_{\mathcal R} d(\mathcal R\mathcal N,\mathcal M) \le d(\widehat{\mathcal N},\widehat{\mathcal N}\widehat{\mathcal M}),
$$

where $\mathcal R$ ranges over the quantum channels from operators on $B$ to operators on $B'$ and $d$ is the [worst-case Bures distance](entanglement-fidelity-and-bures-distance-between-channels.md).

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Complementary channel and coherent-information representation](../../quantum-shannon-theory/quantum-channel-capacities/coherent-information-and-complementary-channel.md)
- [Entanglement fidelity and Bures distance between quantum channels](entanglement-fidelity-and-bures-distance-between-channels.md)

## Proof depends on

- [Optimal recovery and the complementary channels](optimal-recovery-and-the-complementary-channels.md)
- [The worst-case Bures distance between channels satisfies the triangle inequality](worst-case-bures-distance-triangle-inequality.md)
- [Monotonicity of fidelity under channels](../../quantum-operations/monotonicity-of-fidelity-under-channels.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Remarks

The source's claims beyond the statement above. Computing $d(\widehat{\mathcal N},\widehat{\mathcal N}\widehat{\mathcal M})$ needs a convex maximization over input states only (p. 3), and a recovery channel $\widetilde{\mathcal R}$ with $d(\widetilde{\mathcal R}\mathcal N,\mathcal M) \le d(\widehat{\mathcal N},\widehat{\mathcal N}\widehat{\mathcal M})$ can be built from a saddle point of the function used in the proof of Theorem 1 (Eq. (8), p. 4).

## Sources

- Cédric Bény and Ognyan Oreshkov, "General conditions for approximate quantum error correction and near-optimal recovery channels", *Physical Review Letters* 104, 120501 (2010), doi:[10.1103/PhysRevLett.104.120501](https://doi.org/10.1103/PhysRevLett.104.120501) (not read; unverified); read in arXiv:0907.5391v4, <https://arxiv.org/abs/0907.5391v4>, whose equation numbers and page numbers are used: p. 3, Corollary 3 with Eq. (7), its proof and the paragraph after it; p. 4, Eq. (8).
