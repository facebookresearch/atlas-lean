# An MKTP reduction for isomorphism with no false negatives

An instance $x$ specifies two objects in a universe $\Omega_x$ acted on by a finite group $H_x$. Suppose that the uniform distribution on $H_x$ is uniformly samplable in polynomial time, the action is computable in ZPP, and the object representation has a ZPP-computable complete invariant. For $w\in\Omega_x$, let $\operatorname{Aut}(w)=\{h\in H_x:h(w)=w\}$. Suppose there is a PAC overestimator for

$$
(x,w)\longmapsto\log_2\!\left(|H_x|/|\operatorname{Aut}(w)|\right)
$$

with additive deviation $1/4$, computable in randomized time polynomial in $|x|$ with an MKTP oracle. Then same-orbit membership belongs to $\mathrm{coRP}^{\mathrm{MKTP}}$: yes-instances are always accepted, and no-instances are rejected with probability at least $1/2$.

## Proof idea

For each object separately, run the PAC overestimator independently a polynomial number of times and keep the minimum. The resulting estimates $\tilde s_0$ and $\tilde s_1$ are each within $1/4$ of the corresponding log orbit size except with exponentially small probability; even on failure neither estimate can be more than $1/4$ too low. Only then take $\tilde s=\min(\tilde s_0,\tilde s_1)$ and set the threshold to $t(\tilde s+1/2)$. For each of $t$ independent samples, a fair bit chooses one object and the sampler produces the invariant of a random translate. On distinct orbits the invariant reveals the choice bit, and the concatenation usually has KT complexity above the threshold. On a common orbit the flat-distribution encoding bound keeps the KT complexity of every concatenation at most the threshold for a sufficiently large polynomial sample count.

## Depends on

- [Isomorphism as an orbit decision problem](isomorphism-as-an-orbit-decision-problem.md)
- [Uniform polynomial-time sampling within a multiplicative factor](multiplicative-sampling-of-distribution-ensembles.md)
- [Complete invariant of a representation](complete-invariant-of-a-representation.md)
- [One-sided probably-approximately-correct estimators](one-sided-pac-estimators.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [The class coRP](../../../complexity-classes/time-and-space-complexity-classes/co-rp.md)
- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)

## Proof depends on

- [Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer](../../../../GroupTheory/permutation-groups/group-actions/orbit-stabilizer-formula.md)
- [Estimating entropy from the KT complexity per sample](isomorphism-proof-tools/entropy-from-amortized-kt-complexity.md)
- [Counting and block encoding for KT estimates](isomorphism-proof-tools/counting-and-block-encoding-for-kt.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, amplification following Definition 4.4 and the proof of Theorem 5.2(b) (Theorem 2(b) in [arXiv v1](https://arxiv.org/abs/1710.09806v1)).
