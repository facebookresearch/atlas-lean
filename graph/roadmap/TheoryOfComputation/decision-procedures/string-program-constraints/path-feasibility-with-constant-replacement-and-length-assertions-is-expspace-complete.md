# Path feasibility with constant replacement, reverse, one-way transducers and length assertions is EXPSPACE-complete

Adding linear assertions over lengths, letter counts and integer variables keeps path feasibility of loop-free string programs with concatenation, replaceAll with a constant replacement word, reverse and one-way finite transducers in exponential space.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\circ, \mathrm{sreplaceAll}, \mathrm{reverse}, \mathrm{FT}]$ extended with length assertions is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)-complete.

## Remarks

The source's claims beyond the statement above. "We remark that, in contrast, if SL[◦, replaceAll, reverse, FFT] is extended with length constraints, then the path feasibility problem becomes undecidable, which has already been shown in [18]." (Section 5.2, before Definition 5.8; see [replaceAll with length constraints is undecidable](replaceall-with-length-constraints-is-undecidable.md).) "It follows that we obtain a symbolic execution of polynomial size that contains only FTs, regular constraints and length assertions. The expspace upper bound follows from [42, Theorem 12]." (Appendix D.) "Therefore, the size of S3 is at most exponential in that of S1." (Section 5.2, the third step of the procedure of Theorem 5.6, which Appendix D adapts.)

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Path feasibility with constant replacement, reverse and one-way transducers is EXPSPACE-complete](path-feasibility-with-constant-replacement-is-expspace-complete.md)
- [Straight-line constraints with length and character constraints](straight-line-constraints-with-length-and-character-constraints.md)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.2, Definition 5.8, Theorem 5.9 and the text after it, and Appendix D.
- A. W. Lin and P. Barceló, "String solving with word equations and transducers: towards a logic for analysing mutation XSS", POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641); full version arXiv:1511.01633v1, <https://arxiv.org/abs/1511.01633v1>: Theorem 12 and Sections 5.1.1 to 5.1.3 (Lemma 13 and the polynomial-space procedure for the concatenation-free formulas).
