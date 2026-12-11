# Productivity of the erasing Fractran simulation

For every Fractran program $F$, the PD0L system obtained by its erasing encoding is productive if and only if $F$ does not halt on input $2$. In other words, iterating the cyclic morphisms on the seed produces an infinite word exactly when the run starting at $2$ has infinitely many steps.

The proof follows the successive suffixes appended to the seed. A value $N$ in the run is represented by a block of $N$ letters $a$. Two substitutions take this block through a quotient-and-remainder phase to the block for the next Fractran value. If no fraction applies, the next uppercase block is erased and no later suffix contributes a letter.

## Depends on

- [The erasing PD0L encoding of a Fractran program](erasing-fractran-encoding.md)
- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)

## Proof depends on

- [Concatenation under a cyclic substitution](cyclic-substitution-on-concatenation.md)
- [One Fractran step in two PD0L phases](two-phases-per-fractran-step.md)
- [Fraction selection by a residue](fraction-selection-by-residue.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), §3, Lemma 3.5 and its proof using Lemmas 1.2, 3.2 and 3.4.
