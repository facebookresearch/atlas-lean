# BPP is contained in ZPP relative to MCSP

With an MCSP oracle, two-sided-error randomized polynomial time collapses to zero error: $\mathrm{BPP}\subseteq\mathrm{ZPP}^{\mathrm{MCSP}}$. Consequently, if MCSP is in P then $\mathrm{BPP}\subseteq\mathrm{ZPP}$.

**Theorem (Kabanets–Cai).** $\mathrm{BPP}\subseteq\mathrm{ZPP}^{\mathrm{MCSP}}$, where MCSP takes the truth table of an $n$-variable Boolean function (of length $2^n$) and a size bound in binary. In particular, if $\mathrm{MCSP}\in\mathrm{P}$ then $\mathrm{BPP}\subseteq\mathrm{ZPP}$.

## Remarks

The source's claims beyond the statement above. Kabanets and Cai write: "We should point out that the result of Theorem 12 would follow trivially from the well-known inclusion $\mathrm{BPP} \subseteq \mathrm{ZPP}^{\mathrm{NP}}$ if one could show that MCSP is NP-hard. However, as we argue below, the proof that MCSP is NP-hard (if it is indeed true) is beyond the current state of the art of theoretical computer science." (Section 2.5).

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)
- [Pseudorandom generator built from a given hard truth table](pseudorandom-generator-from-a-hard-truth-table.md)
- [P is contained in P/poly](../../../complexity-classes/time-and-space-complexity-classes/p-is-contained-in-p-poly.md)

## Expansion

Known unstated prerequisites needed before this node is ready for formalization:

- A definition of ZPP relative to an oracle (zero-error probabilistic polynomial-time oracle machines, or $\mathrm{RP}^O \cap \mathrm{coRP}^O$): no page defines it, and [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md) gives only the deterministic query model.

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999, ECCC TR99-045, <https://eccc.weizmann.ac.il/report/1999/045/>, whose numbering the locators follow: Section 2.5, Theorem 12 and Corollary 13.
