# Whether the word computed by a Fractran program contains the letter 1 is undecidable

No algorithm decides, for a Fractran program that computes an infinite binary word, whether the letter $1$ occurs in that word.

**Lemma (Endrullis and Hendriks).** There is no algorithm that, given a [Fractran program](../../../computability/generalized-collatz-problem/fractran-programs.md) $F$ that [computes an infinite word](words-computed-by-fractran-programs.md) $W_F$, decides whether the letter $1$ occurs in $W_F$.

Here an algorithm is a [multi-stack machine deciding a predicate](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for a coding of Fractran programs by natural numbers that is computable in both directions, and it only has to answer correctly on programs that compute infinite words.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)
- [Words computed by Fractran programs](words-computed-by-fractran-programs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of a Fractran program started at 2 is Σ⁰₁-complete](fractran-halting-on-input-two-is-sigma01-complete.md)

## Sources

- J. Endrullis and D. Hendriks, "On periodically iterated morphisms", in *Proceedings of the Joint Meeting of the 23rd EACSL Annual Conference on Computer Science Logic and the 29th Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, ACM, 2014, pp. 1–10, doi:10.1145/2603088.2603152; read in arXiv:1207.2336v1: the proof of Theorem 4.15 (p. 23), with Remark 2.4 (p. 10), in the numbering of that version.
