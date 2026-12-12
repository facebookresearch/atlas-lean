# Path feasibility with functional transducers, replaceAll and reverse is EXPSPACE-complete

Path feasibility of loop-free string programs built from concatenation, replaceAll, reverse and functional one-way transducers, with recognisable assertions, is complete for exponential space.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\circ, \mathrm{replaceAll}, \mathrm{reverse}, \mathrm{FFT}]$ is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)-complete.

## Remarks

The source's claims beyond the statement above. "For the expspace lower bound, it has been shown in [42] that SL with FFT and ◦ is expspace-hard. (Note that all transducers used in the reduction therein are functional.)" (Section 5.1, after Proposition 5.4; [42] is Lin and Barceló's paper, treated for straight-line constraints on [straight-line transducer constraints are EXPSPACE-complete](straight-line-transducer-constraints-are-expspace-complete.md).)

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Path feasibility with functional transducers, replaceAll and reverse is in EXPSPACE](path-feasibility-with-functional-transducers-is-in-expspace.md)
- [Path feasibility of replaceAll programs is EXPSPACE-hard](path-feasibility-of-replaceall-is-expspace-hard.md)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.1, Theorem 5.1 and the text after Proposition 5.4.
