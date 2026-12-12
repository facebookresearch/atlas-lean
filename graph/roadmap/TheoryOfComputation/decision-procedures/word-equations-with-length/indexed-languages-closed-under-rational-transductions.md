# Indexed languages are effectively closed under rational transductions

Given an indexed grammar for a language $L \subseteq \Sigma^*$ and a finite-state transducer recognizing a rational relation $R \subseteq \Sigma^* \times \Gamma^*$, one can compute an indexed grammar for the language $RL \subseteq \Gamma^*$. In particular the image of an indexed language under a rational transduction is an indexed language.

## Depends on

- [Indexed grammars and indexed languages](indexed-grammars.md)
- [Finite-state transducers and rational relations](finite-state-transducers-and-rational-relations.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source calls the statement "well-known" and gives neither a reference nor a proof. It contrasts it with the EDT0L languages, which it says "are not closed under rational transductions", citing Ehrenfeucht, Rozenberg and Skyum, *Theoretical Computer Science* 1(4) (1976), Lemma 3.7.

## Sources

- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 4 ("Transductions": "It is well-known that indexed languages are (effectively) closed under applying rational transductions. In other words, for every indexed language $L$, we can compute an indexed grammar for the language $RL$"; and the remark after the proof of Theorem 5).
