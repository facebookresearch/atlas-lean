# The padded halting problem is RE-complete

For every computable $f:\mathbb{N}\to\mathbb{N}$ (one that some Turing machine computes, halting on every input $n$ with output $f(n)$) with $f(n)\ge n$ for every $n$, the [$f$-padded halting problem](padded-halting-problem.md) $\mathrm{PADDEDHALTING}_f$ is [RE-complete](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md).

## Depends on

- [The padded halting problem](padded-halting-problem.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [The halting set is recognizable](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-halting-set.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Recognizability transfers down many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/of-many-one-reducible.md)

## Expansion

- Establish RE-completeness for $\mathrm{HALTING}$ in Definition 17. The [halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/halting-set.md) above consists of numbers of partial recursive codes that halt on input $0$, whereas $\mathrm{HALTING}$ consists of binary strings on which the fixed universal machine $M$ halts. Give computable many-one reductions in both directions, specifying the coding of all finite binary strings, including the empty string and strings with leading zeros.
- Check the padding and truncation reductions after Definition 17 when $f$ takes the same value at different input lengths. In particular, show that a member and a nonmember of $\mathrm{HALTING}$ cannot yield the same padded string.

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: remark after Definition 17 (p. 71:16).
- E. Culf, K. Mastel, C. Paddock and T. Spirig, *The Quantum Smooth Label Cover Problem Is Undecidable*, ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: §4, Definition 17 (p. 71:16), for the fixed universal machine, its input language and the zero padding.
