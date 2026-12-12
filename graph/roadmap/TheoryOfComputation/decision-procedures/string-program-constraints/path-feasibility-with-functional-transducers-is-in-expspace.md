# Path feasibility with functional transducers, replaceAll and reverse is in EXPSPACE

Path feasibility of loop-free string programs built from concatenation, replaceAll, reverse and functional one-way transducers, with recognisable assertions, is decidable in exponential space.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\circ, \mathrm{replaceAll}, \mathrm{reverse}, \mathrm{FFT}]$, for programs given with their regular expressions, transducers and assertion automata written explicitly, is in [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md).

## Remarks

The source's claims beyond the statement above. "For $f = \mathrm{replaceAll}_e$, the result was shown in [18]" (Appendix B, proof of Lemma B.1; [18] is the 2018 replaceAll paper cited in Sources).

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md)
- [Pre-images of partial functions distribute over intersections of regular languages](pre-images-of-functions-distribute-over-intersection.md)
- [Savitch's theorem](../../complexity-classes/savitch.md)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.1, Proposition 5.4, and Appendix B (Lemma B.1 and the proof of Proposition 5.4), with Definition 5.3 (conjunctive finite automata) and Fact 1.
- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: cited by the source for the pre-image under replaceAll in Lemma B.1.
