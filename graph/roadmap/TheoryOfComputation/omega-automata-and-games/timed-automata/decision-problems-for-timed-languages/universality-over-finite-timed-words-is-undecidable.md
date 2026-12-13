# Universality of timed automata over finite timed words is undecidable

No algorithm decides whether a timed automaton accepts every finite timed word over its alphabet.

**Theorem.** It is undecidable, given a [timed automaton](timed-automata-over-finite-timed-words.md) $\mathcal{A}$ over an alphabet $\Sigma$, whether $L(\mathcal{A}) = (\mathcal{R} \times \Sigma)^\star$, the set of all finite timed words over $\Sigma$, where $\mathcal{R}$ is the set of positive real numbers.

Over infinite timed words the corresponding question for timed Büchi automata is [Π¹₁-hard](../universality-of-timed-automata-is-undecidable.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Remarks

The source's claims beyond the statement above. Adams, Ouaknine and Worrell strengthen the result in their own time model: their Theorem 2 reads "Over strongly monotonic time, the universality problem is undecidable for timed automata with a single state, a single-event alphabet, and using clock constants 1, 2, and 3 only". Their strongly monotonic words require strictly increasing timestamps but allow a first event at time $0$, which the positive delays of $\mathcal{R}$ exclude, so that strengthening is not stated here. Finkel states the result above in this page's model but credits it to Alur and Dill, whose Theorem 5.2 is the corresponding statement for infinite timed words.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in [arXiv:0712.1363v1](https://arxiv.org/abs/0712.1363v1), whose numbering is used, the published text not having been checked. Section 2 fixes the time model this page uses, "The set of positive reals will be denoted $\mathcal{R}$" with a finite timed word $t_1.a_1 \dots t_n.a_n$ whose $t_i \in \mathcal{R}$ are the time lapses between events, and Section 3 states the result: "We shall use the undecidability of the universality problem for timed regular languages: one cannot decide, for a given timed automaton $\mathcal{A}$ with input alphabet $\Sigma$, whether $L(\mathcal{A}) = (\mathcal{R} \times \Sigma)^\star$", crediting Alur and Dill.
- S. Adams, J. Ouaknine and J. Worrell, "Undecidability of universality for timed automata with minimal resources", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2007)*, Lecture Notes in Computer Science 4763, pp. 25–37, Springer, 2007, doi:[10.1007/978-3-540-75454-1_4](https://doi.org/10.1007/978-3-540-75454-1_4); read in the first author's copy: Theorem 2, "Over strongly monotonic time, the universality problem is undecidable for timed automata with a single state, a single-event alphabet, and using clock constants 1, 2, and 3 only", and Section 3.1, which records that Alur and Dill's general proof works over both weakly and strongly monotonic time. Their strongly monotonic words require strictly increasing timestamps but allow a first event at time $0$, which the positive delays of $\mathcal{R}$ exclude.
- J. Ouaknine and J. Worrell, "On the language inclusion problem for timed automata: closing a decidability gap", in *19th Annual IEEE Symposium on Logic in Computer Science (LICS 2004)*, pp. 54–63, IEEE, 2004, doi:[10.1109/LICS.2004.1319600](https://doi.org/10.1109/LICS.2004.1319600); read in the authors' copy: Section 3, where "a timed trace is a finite sequence of timed events", and Theorem 21 with its footnote 6, which gives further restricted forms. Their default time is weakly monotonic, allowing zero delays, so over the strongly monotonic time of this page their case (1) needs a two-event alphabet.
- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8); read in the authors' copy: Theorem 5.2, page 211, the corresponding statement for infinite timed words, the setting of that paper.
