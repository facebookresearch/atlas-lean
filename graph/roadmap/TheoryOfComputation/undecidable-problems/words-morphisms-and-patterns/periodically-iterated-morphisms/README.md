# Periodically iterated morphisms

Iterating a cyclic list of morphisms can encode a Fractran computation in a word. Endrullis and Hendriks use two encodings: a non-erasing one in which a letter signals halting, and an erasing one in which an infinite word signals non-halting. Non-erasing and productive are different conditions: the period-one identity morphism with seed $a$ generates just the finite word $a$.

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [Concatenation under a cyclic substitution](cyclic-substitution-on-concatenation.md)

## The decision problems

- [Undecidability of letter occurrence in a PD0L word](undecidable-letter-occurrence.md)
- [Undecidability of infinite letter occurrence in a PD0L word](undecidable-infinite-letter-occurrence.md)
- [The first-order theory of PD0L words is uniformly undecidable](undecidable-first-order-theory.md)
- [Equality of PD0L words is undecidable](undecidable-word-equality.md)
- [Productivity of PD0L systems is Π⁰₁-complete](productivity-is-pi01-complete.md)

## Fractran and the two simulations

- [Halting on input 2 for Fractran programs](fractran-halting-on-two.md)
- [Fraction selection by a residue](fraction-selection-by-residue.md)
- [The binary output of a Fractran program](binary-output-of-fractran.md)
- [Renaming the primes of a Fractran program](renaming-fractran-primes.md)
- [Signaling Fractran halting with an infinite binary output](fractran-halting-signal.md)
- [Output blocks in the non-erasing Fractran simulation](non-erasing-output-blocks.md)
- [Transferring the digit 1 from Fractran output to a PD0L word](transfer-of-the-output-digit-one.md)
- [The erasing PD0L encoding of a Fractran program](erasing-fractran-encoding.md)
- [One Fractran step in two PD0L phases](two-phases-per-fractran-step.md)
- [Productivity of the erasing Fractran simulation](productivity-of-the-fractran-simulation.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), *Proceedings of CSL-LICS 2014*, pp. 1–10. The pages use the numbering in [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), §§1–4. Fractran is J. H. Conway's programming language.
- For the contrast with a single morphism: K. Čulik II and T. Harju, “The ω-sequence problem for D0L systems is decidable”, *JACM* 31 (1984), pp. 282–298 (equality); O. Carton and W. Thomas, “The monadic theory of morphic infinite words and generalizations”, *Information and Computation* 176 (2002), pp. 51–65 (decidability of the monadic second-order theory of morphic words). Endrullis and Hendriks cite these results immediately before Corollaries 4.17 and 4.16, respectively.
