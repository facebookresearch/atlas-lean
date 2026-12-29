# Truth-table NP-hardness of MOCSP implies EXP ≠ ZPP

A *polynomial-time truth-table reduction* from a language $A$ to a language $B$ computes from each string $x$, in polynomial time, a list of queries $q_1, \ldots, q_k$ fixed before any answer is known, and then decides whether $x \in A$ in polynomial time from $x$ and the bits telling whether each $q_j$ lies in $B$.

**Theorem (Ilango, after Murray and Williams).** If every language in NP reduces to [MOCSP](mocsp-circuit-minimization-with-an-input-oracle.md) by a polynomial-time truth-table reduction, then $\mathrm{EXP} \ne \mathrm{NP} \cap \mathrm{P/poly}$. Consequently $\mathrm{EXP} \ne \mathrm{ZPP}$.

## Depends on

- [MOCSP: circuit minimization with an oracle truth table in the input](mocsp-circuit-minimization-with-an-input-oracle.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)

## Proof depends on

- [Truth-table NP-hardness of MOCSP and small circuits for EXP collapse NEXP to EXP](truth-table-np-hardness-of-mocsp-collapses-nexp.md)
- [NP ⊆ NQP ⊆ NEXP, with both inclusions strict](../../algorithmic-method-nqp-and-almost-everywhere-bounds/nqp-strict-sandwich.md)
- [ZPP is contained in RP](../../../complexity-classes/time-and-space-complexity-classes/zpp-subset-rp.md)
- [RP is contained in NP](../../../randomized-and-quantum-complexity/bounded-error-probabilistic-classes-rp-and-bpp/rp-subset-np.md)
- [RP is contained in BPP](../../../randomized-and-quantum-complexity/bounded-error-probabilistic-classes-rp-and-bpp/rp-subset-bpp.md)
- [Adleman's theorem: BPP is contained in P/poly](../../../randomized-and-quantum-complexity/randomized-computation/adleman.md)

## Sources

- Rahul Ilango, *Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]*, 11th Innovations in Theoretical Computer Science Conference (ITCS 2020), Leibniz International Proceedings in Informatics (LIPIcs) 151, pp. 34:1–34:26, 2020, <https://doi.org/10.4230/LIPIcs.ITCS.2020.34> (CC BY 3.0): Theorem 1.2, p. 34:4, which the source calls essentially proven by Hitchcock and Pavan and by Murray and Williams, and Appendix B, Theorem B.2 and its proof, p. 34:26, which credits the nondeterministic time hierarchy to Žák, its reference [32] (not read; unverified).
- Cody D. Murray and R. Ryan Williams, *On the (Non) NP-Hardness of Computing Circuit Complexity*, Theory of Computing 13, article 4, pp. 1–22, 2017, <https://doi.org/10.4086/toc.2017.v013a004> (CC BY): Theorem 1.6, p. 5, and its proof, p. 14, the same argument for MCSP under polynomial-time many-one reductions.
