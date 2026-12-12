# Path feasibility of replaceAll programs is EXPSPACE-hard

Path feasibility of loop-free string programs that use only replaceAll, with recognisable assertions, is EXPSPACE-hard.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\mathrm{replaceAll}]$ is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)-hard.

## Remarks

The source's claims beyond the statement above. "In fact, this holds even when only single characters are replaced." (Appendix C, first paragraph; also "Moreover, this holds even in the single-letter case.", Appendix C.4.) "Note, we use different symbols for each bit position of the binary encoding." (Appendix C, the form of the encoded tiling solution.) "The proof of the above proposition is by a reduction from a tiling problem over an exponentially wide corridor (see Section 4.2 for a definition)." (Section 5.1, after Proposition 5.5.) "Tiling problems characterise many complexity classes [11]." (Appendix A.1; [11] is E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*.)

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.1, Proposition 5.5, Appendix A.1 (tiling problems and the facts used) and Appendix C (the proof of Proposition 5.5, Sections C.1 to C.4).
