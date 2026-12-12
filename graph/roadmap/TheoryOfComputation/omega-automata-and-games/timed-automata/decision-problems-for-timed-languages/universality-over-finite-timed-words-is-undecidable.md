# Universality of timed automata over finite timed words is undecidable

No algorithm decides whether a timed automaton accepts every finite timed word over its alphabet.

**Theorem.** It is undecidable, given a [timed automaton](timed-automata-over-finite-timed-words.md) $\mathcal{A}$ over an alphabet $\Sigma$, whether $L(\mathcal{A}) = (\mathcal{R} \times \Sigma)^\star$, the set of all finite timed words over $\Sigma$, where $\mathcal{R}$ is the set of positive real numbers. The question remains undecidable when $\mathcal{A}$ has two clocks and a one-event alphabet, and when $\mathcal{A}$ has two clocks and uses a single nonzero constant.

Over infinite timed words the corresponding question for timed Büchi automata is [Π¹₁-hard](../universality-of-timed-automata-is-undecidable.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- J. Ouaknine and J. Worrell, "On the language inclusion problem for timed automata: closing a decidability gap", in *19th Annual IEEE Symposium on Logic in Computer Science (LICS 2004)*, pp. 54–63, IEEE, 2004, doi:[10.1109/LICS.2004.1319600](https://doi.org/10.1109/LICS.2004.1319600); read in the authors' copy: Section 3, where "a timed trace is a finite sequence of timed events" and $TT$ is the set of all timed traces, and Section 5, whose Theorem 21 gives the restricted forms above and which records that for arbitrary timed automata the problem "was shown to be undecidable" by Alur and Dill.
- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8); read in the authors' copy: Theorem 5.2, page 211, which proves the corresponding statement for infinite timed words, the setting of that paper.
