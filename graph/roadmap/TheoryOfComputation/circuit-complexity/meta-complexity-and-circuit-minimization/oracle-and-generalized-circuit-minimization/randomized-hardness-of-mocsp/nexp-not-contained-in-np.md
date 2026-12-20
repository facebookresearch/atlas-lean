# Nondeterministic exponential time is not contained in NP

There is a language of binary strings in $\mathrm{NEXP}$ that is not in $\mathrm{NP}$. That is, a nondeterministic machine decides this language in time $2^{p(n)}$ for some polynomial $p$, but no nondeterministic polynomial-time machine decides it.

## Depends on

- [The complexity class NEXP](../../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Nondeterministic time hierarchy for constructible time bounds](nondeterministic-time-hierarchy.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Appendix B, final contradiction in the proof of Theorem B.2, p. 34:26.
- Cody D. Murray and R. Ryan Williams, [“On the (Non) NP-Hardness of Computing Circuit Complexity”](https://theoryofcomputing.org/articles/v013a004/v013a004.pdf), *Theory of Computing* 13(4), 2017, §4.1, proof of Theorem 1.6, p. 14.
