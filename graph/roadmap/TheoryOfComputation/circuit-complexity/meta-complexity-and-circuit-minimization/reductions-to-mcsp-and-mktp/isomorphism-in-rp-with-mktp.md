# An MKTP reduction for isomorphism with no false positives

Consider the problem of deciding whether two represented objects belong to the same orbit of a finite group $H_x$ acting on $\Omega_x$, as specified by the instance $x$. Suppose that the uniform distribution on $H_x$ is uniformly samplable in polynomial time, the group action is computable in zero-error probabilistic polynomial time, and the representation of $\Omega_x$ has a complete invariant computable in zero-error probabilistic polynomial time.

Then the problem belongs to $\mathrm{RP}^{\mathrm{MKTP}}$: a randomized polynomial-time machine with an oracle for minimum KT complexity never accepts a no-instance and accepts a yes-instance with probability at least $1/2$.

## Proof idea

The proof uses the oracle to invert a circuit sampling the complete invariant of a random translate of the second object. A preimage giving the sampled invariant of a translate of the first object witnesses that the two orbits meet. Inversion succeeds with inverse-polynomial probability in the same-orbit case; only a checked match is accepted.

## Depends on

- [Isomorphism as an orbit decision problem](isomorphism-as-an-orbit-decision-problem.md)
- [Uniform polynomial-time sampling within a multiplicative factor](multiplicative-sampling-of-distribution-ensembles.md)
- [Complete invariant of a representation](complete-invariant-of-a-representation.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [The class RP](../../../complexity-classes/time-and-space-complexity-classes/rp.md)
- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)

## Proof depends on

- [Dense KT-random oracles invert polynomial-time functions](kt-random-oracles-invert-polynomial-time-functions.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, Theorem 5.2(a) and its proof (Theorem 2(a) in [arXiv v1](https://arxiv.org/abs/1710.09806v1)).
