# An infinite finitely presented periodic group, as a statement

This is the statement that there is an infinite, finitely presented, periodic group (the order of each element may depend on the element). Here finitely presented means finitely many generators and finitely many relators, the quotient of the free group by their normal closure, and periodic means that every element $g$ has $g^m=1$ for some positive natural number $m$. No common exponent is asserted.

The finitely presented Burnside question asks whether a periodic group with an ordinary finite presentation must be finite. Ol'shanskii and Sapir (2003) single it out among questions about finitely presented groups with unusual properties: "Probably the most famous problem in that series is the problem about finding a finitely presented infinite torsion group". As the preprint cited below recalls, it is separate from Burnside's question for finitely generated periodic groups (Burnside 1902), which Golod answered negatively in 1964, and from the bounded-exponent question, which Novikov and Adian answered negatively in 1968. A proof of the statement here has been claimed in an OpenAI preprint, "An infinite finitely presented periodic group" (23 September 2026, Theorem 1.1, first sentence). The source is a preprint; no published version is listed.

The cited formal development of the statement here has been checked independently by the maintainers on 9 December 2026 (all checks passed).

## Proof depends on

- [An infinite finitely presented periodic Steinberg group, as a statement](characteristic-two-periodic-steinberg-group.md).

## Sources

- [Claimed statement: `OAI.SourceBurnside.thm_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PeriodicGroup.lean#L9-L52), in the formal development in the openai/math repository at commit 3344da59, with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PeriodicGroup.json), which permits only the axioms propext, Quot.sound and Classical.choice; this page states its conjunct `BurnsideStatement`.
- A. Yu. Ol'shanskii and M. V. Sapir, *Non-amenable finitely presented torsion-by-cyclic groups*, Publ. Math. Inst. Hautes Études Sci. 96 (2003), 43–169, <https://doi.org/10.1007/s10240-002-0006-7>: Section 1; read in [arXiv:math/0208237](https://arxiv.org/abs/math/0208237).
- OpenAI, *An infinite finitely presented periodic group* (23 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
