# Output blocks in the non-erasing Fractran simulation

This node covers the two phases of Endrullis and Hendriks’s non-erasing simulation. The input is a Fractran program run from $2$, written with a common denominator $d$ divisible by $3$ and $5$. The PD0L system has period $d$. The position of its output marker encodes a remainder modulo $d$, so that the morphisms can test divisibility by the two output primes.

## Expansion

Give the letter images in Definition 4.3 and the two phase transitions in Lemma 4.7. The second transition requires a defined Fractran step; when the program computes an infinite binary word on input $2$, identify its accumulated prefix in each successive block, distinguishing the lowercase and uppercase markers as in the proof of Lemma 4.8. For the occurrence reduction, the necessary conclusion is exactly the transfer of the digit $1$ in the first paragraph of the proof of Theorem 4.15.

## Depends on

- [The binary output of a Fractran program](binary-output-of-fractran.md)
- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)

## Proof depends on

- [Concatenation under a cyclic substitution](cyclic-substitution-on-concatenation.md)
- [Fraction selection by a residue](fraction-selection-by-residue.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Definition 4.3, Remark 4.4, Lemma 4.7, the block formulas in the proof of Lemma 4.8, and the proof of Theorem 4.15.
