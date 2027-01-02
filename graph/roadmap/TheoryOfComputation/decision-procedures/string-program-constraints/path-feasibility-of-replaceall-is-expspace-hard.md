# Path feasibility of replaceAll programs is EXPSPACE-hard

Path feasibility of loop-free string programs that use only replaceAll, with recognisable assertions, is EXPSPACE-hard, with the alphabet part of the input.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\mathrm{replaceAll}]$ is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)-hard, with the alphabet part of the input.

## Remarks

The source's claims beyond the statement above. The hardness holds already when every replaceAll replaces a single letter (Appendix C, first paragraph, and Appendix C.4). The proof reduces from a tiling problem over a corridor of exponential width (Section 5.1, after Proposition 5.5; the problem is introduced in Section 4.2). In the encoding of a tiling, each bit position of the binary column addresses has symbols of its own (Appendix C, the form of the encoded solution). That tiling problems capture many complexity classes is taken from [11], E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem* (Appendix A.1).

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

None.

## Expansion

This node still needs its proof broken down; the source proof (Appendix C) has these parts, and a prerequisite page.

Prerequisite to add: EXPSPACE-hardness of tiling problems over an exponentially wide corridor (Appendix A.1 defines the tiling problem $(\Theta, H, V, t_I, t_F)$ and its solutions and cites Börger, Grädel and Gurevich for the facts it uses). No page states it yet; an expansion needs one, with the statement checked against that book.

Reduction. A solution is encoded as one word over an alphabet with a different symbol $0_i$ and $1_i$ for each bit position $i$, with $\#$ between rows and $!$ at both ends, each tile preceded by the binary address of its column. Regular constraints of polynomial size check the shape, the horizontal relation and the order of the addresses. The vertical relation is checked by a program of single-letter replaceAll operations and concatenations (concatenation being expressible by replaceAll) that turns one constraint into exponentially many, one for each column address (Appendix C.1); the automaton that carries the vertical check and its instances are in Appendices C.2 and C.3, and C.4 concludes that the program is satisfiable exactly when the tiling problem has a solution.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.1, Proposition 5.5, Appendix A.1 (tiling problems and the facts used) and Appendix C (the proof of Proposition 5.5, Sections C.1 to C.4).
