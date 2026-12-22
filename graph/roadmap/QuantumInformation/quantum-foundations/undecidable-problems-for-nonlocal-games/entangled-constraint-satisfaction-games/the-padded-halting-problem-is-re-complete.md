# The padded halting problem is RE-complete

For every computable $f:\mathbb{N}\to\mathbb{N}$ (one that some Turing machine computes, halting on every input $n$ with output $f(n)$) with $f(n)\ge n$ for every $n$, the [$f$-padded halting problem](padded-halting-problem.md) $\mathrm{PADDEDHALTING}_f$ is [RE-complete](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md).

## Depends on

- [The padded halting problem](padded-halting-problem.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

None.

## Expansion

- Prove that $\mathrm{HALTING}$ is [RE-complete](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md) (used without proof in Culf, Mastel, Paddock and Spirig, 2026, remark after Definition 17).

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: remark after Definition 17 (p. 71:16).
