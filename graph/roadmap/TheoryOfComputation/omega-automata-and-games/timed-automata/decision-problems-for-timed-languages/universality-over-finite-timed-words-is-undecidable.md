# Universality of timed automata over weakly monotonic finite timed words is undecidable

No algorithm decides whether a timed automaton accepts every finite timed word over its alphabet, where the timed words are weakly monotonic, so that several events may happen at the same time.

**Theorem.** It is undecidable, given a [timed automaton](timed-automata-over-finite-timed-words.md) $\mathcal{A}$ over an alphabet $\Sigma$, whether $\mathcal{A}$ accepts every finite timed word over $\Sigma$, the timed words being weakly monotonic: the timestamps are non-decreasing, so several events may happen at the same time and a first event may happen at time $0$. Runs are as on the linked page, delays being allowed to be $0$.

Over infinite timed words the corresponding question for timed Büchi automata is [Π¹₁-hard](../universality-of-timed-automata-is-undecidable.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Remarks

The source's claims beyond the statement above. Adams, Ouaknine and Worrell also give the strongly monotonic case: their Theorem 2 reads "Over strongly monotonic time, the universality problem is undecidable for timed automata with a single state, a single-event alphabet, and using clock constants 1, 2, and 3 only". Over the positive delays this folder's definition page fixes, none of the cited sources settles the question: strongly monotonic words require strictly increasing timestamps but still allow a first event at time $0$, which positive delays exclude.

## Sources

- S. Adams, J. Ouaknine and J. Worrell, "Undecidability of universality for timed automata with minimal resources", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2007)*, Lecture Notes in Computer Science 4763, pp. 25–37, Springer, 2007, doi:[10.1007/978-3-540-75454-1_4](https://doi.org/10.1007/978-3-540-75454-1_4); read in the open copy at [ora.ox.ac.uk](https://ora.ox.ac.uk/objects/uuid:3d9e1e98-3986-4b34-a4a7-0fe843265755). Theorem 1 settles the statement above: "Over weakly monotonic time, the universality problem is undecidable for timed automata with a single state, a single-event alphabet, and using clock constants 0 and 1 only". Its Remark 2 fixes the model: "Our timed semantics is weakly monotonic, in that it allows multiple events to occur ‘simultaneously’, or, more precisely, with null-duration delays between them." Section 4 carries the proof. Its Theorem 2 is the strongly monotonic case.
- R. Alur and P. Madhusudan, "Decision problems for timed automata: a survey", in *Formal Methods for the Design of Real-Time Systems (SFM-RT 2004)*, Lecture Notes in Computer Science 3185, pp. 1–24, Springer, 2004, doi:[10.1007/978-3-540-30080-9_1](https://doi.org/10.1007/978-3-540-30080-9_1); read in a copy on a course page at [cmi.ac.in](https://www.cmi.ac.in/~madhavan/courses/verification-2011/alur-madhusudan-sfm-2004.pdf). Section 1 allows $\varepsilon$-labeled switches, a wider class than the linked definition page. Section 3.1, Theorem 11, states that universality is undecidable and sketches the two-counter-machine encoding; Section 3.3, after Theorem 14, says that the survey's timed words are weakly monotonic. The survey therefore frames the result and time model rather than settling the statement above.
- J. Ouaknine and J. Worrell, "On the language inclusion problem for timed automata: closing a decidability gap", in *19th Annual IEEE Symposium on Logic in Computer Science (LICS 2004)*, pp. 54–63, IEEE, 2004, doi:[10.1109/LICS.2004.1319600](https://doi.org/10.1109/LICS.2004.1319600); read in the [authors' copy](https://www.cs.ox.ac.uk/james.worrell/univ.pdf). Section 3 defines finite timed traces with nonnegative delays and Remark 5 calls the semantics weakly monotonic. Theorem 21 gives undecidability with two clocks and a one-event alphabet, two clocks and one nonzero clock constant, one location and a one-event alphabet, or one location and one nonzero clock constant; footnote 6 says that the two one-event cases require two events under strongly monotonic time.
- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8); read in the [authors' copy](https://www.cis.upenn.edu/~alur/TCS94.pdf). Section 3.1, Definition 3.1, uses infinite timed words with strictly increasing, unbounded timestamps and notes that the results continue to hold with non-decreasing timestamps; Theorem 5.2 on page 211 is the corresponding infinite-word universality result.
