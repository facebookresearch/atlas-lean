# A distributed automaton that simulates a machine on a numbered linear graph

On a numbered linear graph of $n$ nodes, a machine and a scheduler can run a given Turing machine on $n$ tape cells, accepting exactly the graphs long enough for the machine to halt.

**Lemma.** Given a [Turing machine with a right-unbounded tape](../../../turing-machines/single-tape/turing-machines-with-a-right-unbounded-tape.md) $T$, one can effectively construct an [$\mathrm{NLG}$-distributed automaton](relative-distributed-automata.md) $A^H$ in the class $\mathtt{da\$f}$, relative to the family $\mathrm{NLG}$ of [numbered linear graphs](numbered-linear-graphs.md), such that:

- if $T$ does not halt on the blank tape, then $A^H$ rejects every numbered linear graph;
- if $T$ halts on the blank tape, then there is a threshold $n_0 \in \mathbb{N}$ such that $A^H$ accepts every numbered linear graph of length $n \ge n_0$ and rejects every one of length $n < n_0$.

Here acceptance, rejection and the class $\mathtt{da\$f}$ are those of a relative automaton: $A^H$ is consistent on numbered linear graphs only, and is not a distributed automaton in the unrelative sense. The threshold is the number of tape cells visited by the auxiliary machine the source simulates in place of $T$, which either halts or visits every cell. The automaton is built in the weakest class $\mathtt{da\$f}$ so that the construction lifts to the other classes.

## Depends on

- [Numbered linear graphs](numbered-linear-graphs.md)
- [Distributed automata relative to a class of graphs](relative-distributed-automata.md)
- [Turing machines with a right-unbounded tape](../../../turing-machines/single-tape/turing-machines-with-a-right-unbounded-tape.md)

## Proof depends on

None.

## Remarks

The source's footnote 4 to Lemma 5, p. 8: "Note that Lemma 5 does not constitute a contradiction to $\mathtt{da\$f}$-distributed automata having trivial expressive power, as $A^H$ is only an NLG-distributed automaton, not a distributed automaton."

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering and printed page numbers are used and whose published numbering and text were not checked: Lemma 5, p. 8, with its construction in Section 3.2, pp. 7–8, its footnote 4, p. 8, and its full proof in Appendix A.2.2.
