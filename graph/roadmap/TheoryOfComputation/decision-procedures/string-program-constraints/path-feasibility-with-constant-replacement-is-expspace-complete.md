# Path feasibility with constant replacement, reverse and one-way transducers is EXPSPACE-complete

Path feasibility of loop-free string programs built from concatenation, replaceAll with a constant replacement word, reverse and one-way finite transducers, which need not be functional, with recognisable assertions, is complete for exponential space.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\circ, \mathrm{sreplaceAll}, \mathrm{reverse}, \mathrm{FT}]$ is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)-complete.

## Remarks

The source's claims beyond the statement above. "The lower-bound in Theorem 5.6 follows from that in [42] for ◦ and FTs." (Section 5.2, after Theorem 5.6; [42] is Lin and Barceló's paper, treated for straight-line constraints on [straight-line transducer constraints are EXPSPACE-complete](straight-line-transducer-constraints-are-expspace-complete.md).)

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Acyclic transducer constraints are PSPACE-complete](acyclic-transducer-constraints-are-pspace-complete.md)
- [Straight-line transducer constraints are EXPSPACE-complete](straight-line-transducer-constraints-are-expspace-complete.md)
- [Savitch's theorem](../../complexity-classes/savitch.md)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 4.2 (sreplaceAll), Section 5.2, Theorem 5.6 and the four-step procedure after it, with Example 5.7.
