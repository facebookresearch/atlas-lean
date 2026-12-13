# Universality of timed automata over finite timed words is undecidable

No algorithm decides whether a timed automaton accepts every finite timed word over its alphabet, where the timed words are weakly monotonic, so that several events may happen at the same time.

**Theorem.** It is undecidable, given a [timed automaton](timed-automata-over-finite-timed-words.md) $\mathcal{A}$ over an alphabet $\Sigma$, whether $\mathcal{A}$ accepts every finite timed word over $\Sigma$, the timed words being weakly monotonic: the timestamps are non-decreasing, so several events may happen at the same time and a first event may happen at time $0$.

Over infinite timed words the corresponding question for timed Büchi automata is [Π¹₁-hard](../universality-of-timed-automata-is-undecidable.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Remarks

The source's claims beyond the statement above. Over the positive delays this folder's definition page fixes, no source read here settles the question: Finkel states it in that model — "one cannot decide, for a given timed automaton $\mathcal{A}$ with input alphabet $\Sigma$, whether $L(\mathcal{A}) = (\mathcal{R} \times \Sigma)^\star$" (Section 3 of arXiv:0712.1363v1, where $\mathcal{R}$ is the positive reals) — but proves nothing and credits Alur and Dill, whose Theorem 5.2 is the infinite-word statement. The survey's Section 4 gives the strongly monotonic case only for open and for closed timed automata, not for timed automata in general. Adams, Ouaknine and Worrell strengthen the result in their own time model: their Theorem 2 reads "Over strongly monotonic time, the universality problem is undecidable for timed automata with a single state, a single-event alphabet, and using clock constants 1, 2, and 3 only". Their strongly monotonic words require strictly increasing timestamps but allow a first event at time $0$, which the positive delays of $\mathcal{R}$ exclude, so that strengthening is not stated here. Finkel states the result above in this page's model but credits it to Alur and Dill, whose Theorem 5.2 is the corresponding statement for infinite timed words.

## Sources

- R. Alur and P. Madhusudan, "Decision problems for timed automata: a survey", in *Formal Methods for the Design of Real-Time Systems (SFM-RT 2004)*, Lecture Notes in Computer Science 3185, pp. 1–24, Springer, 2004, doi:[10.1007/978-3-540-30080-9_1](https://doi.org/10.1007/978-3-540-30080-9_1); read in the authors' copy at [cmi.ac.in](https://www.cmi.ac.in/~madhavan/courses/verification-2011/alur-madhusudan-sfm-2004.pdf). Section 3.1, Theorem 11, "The universality problem for timed automata is undecidable", crediting Alur and Dill, with the proof sketch that follows it encoding two-counter machine computations. Section 4 fixes the time model: "our definition of timed words allows several events to happen at the same time, i.e. the timed words are weakly monotonic".
- S. Adams, J. Ouaknine and J. Worrell, "Undecidability of universality for timed automata with minimal resources", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2007)*, Lecture Notes in Computer Science 4763, pp. 25–37, Springer, 2007, doi:[10.1007/978-3-540-75454-1_4](https://doi.org/10.1007/978-3-540-75454-1_4); read in the first author's copy: Theorem 2, "Over strongly monotonic time, the universality problem is undecidable for timed automata with a single state, a single-event alphabet, and using clock constants 1, 2, and 3 only", and Section 3.1, which records that Alur and Dill's general proof works over both weakly and strongly monotonic time. Their strongly monotonic words require strictly increasing timestamps but allow a first event at time $0$, which the positive delays of $\mathcal{R}$ exclude.
- J. Ouaknine and J. Worrell, "On the language inclusion problem for timed automata: closing a decidability gap", in *19th Annual IEEE Symposium on Logic in Computer Science (LICS 2004)*, pp. 54–63, IEEE, 2004, doi:[10.1109/LICS.2004.1319600](https://doi.org/10.1109/LICS.2004.1319600); read in the authors' copy: Section 3, where "a timed trace is a finite sequence of timed events", and Theorem 21 with its footnote 6, which gives further restricted forms. Their default time is weakly monotonic, allowing zero delays, so over the strongly monotonic time of this page their case (1) needs a two-event alphabet.
- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8); read in the authors' copy: Theorem 5.2, page 211, the corresponding statement for infinite timed words, the setting of that paper.
