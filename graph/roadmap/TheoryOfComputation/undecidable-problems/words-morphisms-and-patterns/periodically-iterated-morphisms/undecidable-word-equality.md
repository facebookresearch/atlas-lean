# Equality of PD0L words is undecidable

Given two PD0L systems, no algorithm decides whether their generated words are equal. The systems are finite descriptions; the words themselves, read over the union of the two alphabets, need not be given explicitly. The problem remains undecidable even for productive systems with non-erasing morphisms.

Endrullis and Hendriks reduce letter occurrence to this comparison. Given a system and a letter $b$, they form a second system by renaming $b$ to a fresh letter $b'$ throughout the seed and the morphism rules, and letting each new morphism fix the old letter $b$. The two limit words are equal exactly when $b$ is absent from the original word.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of letter occurrence in a PD0L word](undecidable-letter-occurrence.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Corollary 4.17 and its proof, reducing Theorem 4.15(i) to equality.
