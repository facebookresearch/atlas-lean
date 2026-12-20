# Truth-table hardness of MOCSP separates EXP from ZPP

If every language in $\mathrm{NP}$ has a deterministic polynomial-time truth-table reduction to MOCSP, then $\mathrm{EXP}\ne\mathrm{ZPP}$. All oracle queries in the hypothesis must be chosen before the reduction receives any answers.

## Depends on

- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)
- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [ZPP](../../../../complexity-classes/time-and-space-complexity-classes/zpp.md)

## Proof depends on

- [Truth-table hardness of MOCSP separates EXP from NP ∩ P/poly](exp-versus-np-with-small-circuits.md)
- [ZPP is contained in RP](../../../../complexity-classes/time-and-space-complexity-classes/zpp-subset-rp.md)
- [RP is contained in NP](../../../../randomized-and-quantum-complexity/bounded-error-probabilistic-classes-rp-and-bpp/rp-subset-np.md)
- [RP is contained in BPP](../../../../randomized-and-quantum-complexity/bounded-error-probabilistic-classes-rp-and-bpp/rp-subset-bpp.md)
- [Adleman's theorem: BPP is contained in P/poly](../../../../randomized-and-quantum-complexity/adleman.md)
- [NP is contained in PSPACE](../../../../complexity-classes/containments-between-time-and-space-classes/np-subset-pspace.md)
- [PSPACE is contained in EXP](../../../../complexity-classes/containments-between-time-and-space-classes/pspace-subset-exp.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Theorem 1.2 and the consequence in Appendix B, Theorem B.2, pp. 34:4 and 34:26.
