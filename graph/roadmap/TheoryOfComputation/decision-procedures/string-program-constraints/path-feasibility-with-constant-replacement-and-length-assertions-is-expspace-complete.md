# Path feasibility with constant replacement, reverse, one-way transducers and length assertions is EXPSPACE-complete

Adding linear assertions over lengths, letter counts and integer variables keeps path feasibility of loop-free string programs with concatenation, replaceAll with a constant replacement word, reverse and one-way finite transducers in exponential space.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\circ, \mathrm{sreplaceAll}, \mathrm{reverse}, \mathrm{FT}]$ extended with length assertions is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)-complete.

## Remarks

The source's claims beyond the statement above. Extending $\mathrm{SL}[\circ, \mathrm{replaceAll}, \mathrm{reverse}, \mathrm{FFT}]$ with length constraints makes path feasibility undecidable, by the 2018 replaceAll paper [18] (Section 5.2, before Definition 5.8); see [replaceAll with length constraints is undecidable](replaceall-with-length-constraints-is-undecidable.md).

The source gives two sizes for the program without concatenation. In the procedure of Theorem 5.6 its size after the third step is at most exponential in the size after the first step (Section 5.2). Appendix D adapts this procedure to length assertions, but calls the resulting program polynomial in size and takes the upper bound from Theorem 12 of Lin and Barceló [42]. The size can be exponential: repeated assignments $y := x \circ x$ can double the number of segments at each step. The upper bound therefore uses the polynomial-space procedure for the concatenation-free core, as explained below.

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Path feasibility with constant replacement, reverse and one-way transducers is EXPSPACE-complete](path-feasibility-with-constant-replacement-is-expspace-complete.md)
- [Straight-line constraints with length and character constraints](straight-line-constraints-with-length-and-character-constraints.md)

## Expansion

This node still needs its proof broken down (Theorem 5.9 and Appendix D).

Appendix D runs the four steps of the proof of [Theorem 5.6](path-feasibility-with-constant-replacement-is-expspace-complete.md), with each $|x|$ (and $|x|_a$) of a length assertion replaced, when $x$ is split into segments $x_1, \dots, x_k$, by $\sum_i |x_i|$ (and $\sum_i |x_i|_a$), and, where reverse was removed, by the length (or letter count) of the reversed copy.

The source then calls the result a symbolic execution of polynomial size and cites Theorem 12 of Lin and Barceló. This conflicts with Section 5.2, where the program after step (3) is exponential in the input, and Theorem 12 gives space exponential in the formula it is given, so applied to an exponential program it gives only doubly exponential space; the [page for it](straight-line-constraints-with-length-and-character-constraints.md), under Proof depends on, is therefore not the step this proof needs. An expansion must instead use the procedure of Lin and Barceló's Section 5.1.3 on the concatenation-free program: Lemma 13 (a satisfying assignment with words of exponential length and integers of polynomial bit-length), Proposition 14 (the multi-track transducer for the solutions, with states of polynomial size) and the nondeterministic polynomial-space search that guesses the integers and the letters, which is polynomial space in the size of the exponential program and so exponential space in the size of the input. It should state that procedure's result as a page of its own and depend on it. The lower bound is that of Theorem 5.6, since a program without length assertions is a program of the extended fragment.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.2, Definition 5.8, Theorem 5.9 and the text after it, and Appendix D.
- A. W. Lin and P. Barceló, "String solving with word equations and transducers: towards a logic for analysing mutation XSS", POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641); full version arXiv:1511.01633v1, <https://arxiv.org/abs/1511.01633v1>: Theorem 12 and Sections 5.1.1 to 5.1.3 (Lemma 13 and the polynomial-space procedure for the concatenation-free formulas).
