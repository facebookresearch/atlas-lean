# The padded halting problem is RE-complete

The $f$-padded halting problem is RE-complete, by padding from the halting problem and truncating back.

**Theorem (Culf, Mastel, Paddock and Spirig).** For every $f:\mathbb{N}\to\mathbb{N}$ with $f(n)\ge n$ for every $n$, let $\mathrm{PADDEDHALTING}_f$ be the [$f$-padded halting problem](padded-halting-problem.md). There is an $O(f)$-time reduction from the [halting problem](padded-halting-problem.md) to $\mathrm{PADDEDHALTING}_f$ by padding with $0$, and a polynomial-time reduction from $\mathrm{PADDEDHALTING}_f$ to the halting problem by truncating. Therefore $\mathrm{PADDEDHALTING}_f$ is [RE-complete](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-complete.md) (remark after Definition 17).

## Depends on

- [The padded halting problem](padded-halting-problem.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: remark after Definition 17 (p. 71:16).
