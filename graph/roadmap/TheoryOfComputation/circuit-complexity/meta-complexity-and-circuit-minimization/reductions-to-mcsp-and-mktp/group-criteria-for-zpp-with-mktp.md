# Group criteria for zero-error isomorphism with an MKTP oracle

Let $x$ specify two represented objects in a universe $\Omega_x$ on which a finite group $H_x$ acts. Suppose the groups have a string representation $\eta$, and that:

1. The uniform distribution on $H_x$ is uniformly samplable in polynomial time, and the action on $\Omega_x$ is computable in ZPP.
2. The representation of the objects has a ZPP-computable complete invariant.
3. Products and inverses in $H_x$ are computable in ZPP.
4. The map $x\mapsto |H_x|$ has a PAC overestimator of additive deviation $1/8$ computable in $\mathrm{ZPP}^{\mathrm{MKTP}}$.
5. The group representation $\eta$ has a ZPP-computable complete invariant.

Then deciding whether the objects lie in the same orbit belongs to $\mathrm{ZPP}^{\mathrm{MKTP}}$: with an MKTP oracle there is a zero-error randomized algorithm of expected polynomial running time.

## Proof idea

The proof constructs the orbit-entropy overestimate required for the no-false-negative reduction. It finds generators of a subgroup of the stabilizer, with high probability the whole stabilizer, and underestimates the logarithm of that subgroup's order. Section 5.2 combines the stabilizer and ambient-group estimates to obtain deviation $1/4$ for the log orbit size. Combining the two one-sided reductions gives zero error.

## Depends on

- [Isomorphism as an orbit decision problem](isomorphism-as-an-orbit-decision-problem.md)
- [Uniform polynomial-time sampling within a multiplicative factor](multiplicative-sampling-of-distribution-ensembles.md)
- [Complete invariant of a representation](complete-invariant-of-a-representation.md)
- [One-sided probably-approximately-correct estimators](one-sided-pac-estimators.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)

## Proof depends on

- [An MKTP reduction for isomorphism with no false positives](isomorphism-in-rp-with-mktp.md)
- [An MKTP reduction for isomorphism with no false negatives](isomorphism-in-corp-with-mktp.md)
- [Generating a stabilizer with an MKTP oracle](isomorphism-proof-tools/generating-a-stabilizer-with-mktp.md)
- [Underestimating the logarithm of a generated subgroup’s order](isomorphism-proof-tools/estimating-generated-subgroup-log-order.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, Theorem 5.7, with conditions 1 and 2 of Theorem 5.2 and the four-step construction in §5.2 (Theorem 3 in [arXiv v1](https://arxiv.org/abs/1710.09806v1)).
