# Timed regular languages are not closed under shuffle

Two timed regular languages whose shuffle no timed automaton accepts.

**Theorem.** The [shuffle](shuffle-of-timed-languages.md) of timed regular languages is not always timed regular.

Taking $\Sigma = \{a, b\}$, the source's witnesses are $R_1$, the timed words $t_1.a\,1.a\,t_2.a$ with $t_1 + t_2 = 1$, and $R_2$, the timed words $1.b\,s.b$ with $s > 0$; both are timed regular, and the shuffle is not.

## Remarks

The source's claims beyond the statement above. "C. Dima proved in [Dim05] that timed regular expressions with shuffle characterize timed languages accepted by stopwatch automata. This implies that the class of timed regular languages is not closed under shuffle. We proved this result independently in [Fin06]." (Section 5).

## Depends on

- [The shuffle of timed languages](shuffle-of-timed-languages.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 4 with its proof, and the paragraph before it on the independent result through stopwatch automata.
